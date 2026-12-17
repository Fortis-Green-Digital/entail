//! The entail HTTP server. `POST /check` takes spec source as the request body
//! and returns the same diagnostics as `entail check`, as JSON. A body that is
//! not UTF-8 or is over [`MAX_BODY_BYTES`] gets `{"error": "..."}` with a 400
//! or 413 status instead.

use std::process::ExitCode;

use axum::extract::DefaultBodyLimit;
use axum::extract::rejection::StringRejection;
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::{Json, Router, http::StatusCode};
use entail_dsl::Diagnostic;
use serde::Serialize;

/// The largest spec `POST /check` accepts.
const MAX_BODY_BYTES: usize = 1024 * 1024;

#[derive(Serialize)]
struct CheckResponse {
    diagnostics: Vec<Diagnostic>,
}

#[derive(Serialize)]
struct ErrorResponse {
    error: String,
}

fn app() -> Router {
    Router::new()
        .route("/healthz", get(|| async { StatusCode::OK }))
        .route("/check", post(check))
        .layer(DefaultBodyLimit::max(MAX_BODY_BYTES))
}

async fn check(body: Result<String, StringRejection>) -> Response {
    match body {
        Ok(src) => Json(CheckResponse {
            diagnostics: entail_check::check_source(&src),
        })
        .into_response(),
        Err(rejection) => {
            let error = ErrorResponse {
                error: rejection.body_text(),
            };
            (rejection.status(), Json(error)).into_response()
        }
    }
}

#[tokio::main]
async fn main() -> ExitCode {
    let port = match std::env::var("PORT") {
        Err(_) => 8080,
        Ok(port) => match port.parse::<u16>() {
            Ok(port) => port,
            Err(_) => {
                eprintln!("error: PORT must be a number from 0 to 65535, not {port:?}");
                return ExitCode::FAILURE;
            }
        },
    };
    let addr = format!("0.0.0.0:{port}");
    let listener = match tokio::net::TcpListener::bind(&addr).await {
        Ok(listener) => listener,
        Err(error) => {
            eprintln!("error: cannot listen on {addr}: {error}");
            return ExitCode::FAILURE;
        }
    };
    println!("entail-server listening on {addr}");
    if let Err(error) = axum::serve(listener, app()).await {
        eprintln!("error: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::body::Body;
    use axum::http::Request;
    use http_body_util::BodyExt;
    use tower::ServiceExt;

    #[tokio::test]
    async fn check_returns_diagnostics_as_json() {
        let src = r#"req A-1 { the Heater "turn on" }"#;
        let response = app()
            .oneshot(Request::post("/check").body(Body::from(src)).unwrap())
            .await
            .unwrap();
        assert_eq!(response.status(), StatusCode::OK);
        let body = response.into_body().collect().await.unwrap().to_bytes();
        let json: serde_json::Value = serde_json::from_slice(&body).unwrap();
        let diagnostics = json["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{json}");
        assert_eq!(diagnostics[0]["message"], "unexpected \"turn on\"");
        assert_eq!(diagnostics[0]["label"], "expected `shall`");
        assert_eq!(diagnostics[0]["span"]["start"], src.find('"').unwrap());
    }

    #[tokio::test]
    async fn rejected_bodies_get_a_json_error() {
        let oversized = vec![b' '; MAX_BODY_BYTES + 1];
        for (body, status) in [
            (vec![0xff, 0xfe], StatusCode::BAD_REQUEST),
            (oversized, StatusCode::PAYLOAD_TOO_LARGE),
            // A literal, so a wrong MAX_BODY_BYTES cannot move the test with it.
            (vec![b' '; 1024 * 1024], StatusCode::OK),
        ] {
            let response = app()
                .oneshot(Request::post("/check").body(Body::from(body)).unwrap())
                .await
                .unwrap();
            assert_eq!(response.status(), status);
            let body = response.into_body().collect().await.unwrap().to_bytes();
            let json: serde_json::Value = serde_json::from_slice(&body).unwrap();
            assert_eq!(
                json["error"].is_string(),
                status != StatusCode::OK,
                "{json}"
            );
        }
    }
}
