//! A native build of this cdylib leaves `solve`, which the page provides
//! in WebAssembly and the tests define, undefined. Linux's linker allows
//! that in a shared library; macOS's refuses unless told to look the
//! symbol up when the library loads, so `cargo build --workspace` works
//! there too.

fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        println!("cargo:rustc-cdylib-link-arg=-Wl,-undefined,dynamic_lookup");
    }
}
