//! Every diagram of a project, as `entail diagram` writes them, for the CLI
//! and the playground.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt::Display;

use entail_dsl::{Definition, Refinement};
use entail_verify::project::{Product, Scope, products, read, scope};
use entail_verify::{Formal, Move, Solver};

/// The diagrams of `texts`, the files of a project that `entail check`
/// passes, with the products `listed` in its `entail.toml`, as `(file
/// name, D2 text)`: `ontology.d2`, then `{Subject}.states.d2` for each
/// subject whose states a requirement names, sorted by subject. Since the
/// project passes the check, only ontology files define terms, and only
/// spec files hold requirements and name a subject. With `solve`, a solver
/// and the most instances of each kind, then also the moves the solver
/// finds possible, for each such subject a product has, in each product
/// `listed`, as `{Subject}.{product}.steps.d2`, products in the order
/// listed; or with none listed, in the product with every optional
/// component, as `{Subject}.steps.d2`. Fails with a message when the
/// solver fails or its answer and the evaluator disagree, or when two
/// kinds hold each other through lists.
pub fn diagrams<S: Solver>(
    texts: &[&str],
    listed: &[Product],
    solve: Option<(&mut S, usize)>,
) -> Result<Vec<(String, String)>, String>
where
    S::Error: Display,
{
    let mut definitions: Vec<Definition> = Vec::new();
    let mut refinements: Vec<Refinement> = Vec::new();
    let mut parsed = Vec::new();
    for text in texts {
        let (mut spec, _) = entail_dsl::parse(text);
        definitions.append(&mut spec.definitions);
        refinements.append(&mut spec.refinements);
        parsed.push(spec);
    }
    let kinds = entail_verify::kinds(&definitions, &refinements);
    let optional = entail_verify::optional(&definitions);
    let mut requirements: Vec<(String, Formal)> = Vec::new();
    for spec in &parsed {
        let subject = spec.subjects.first().map(|s| s.text.as_str());
        for requirement in &spec.requirements {
            if let Some(formal) = read(requirement, subject, &kinds, &optional) {
                requirements.push((requirement.id.text.clone(), formal));
            }
        }
    }
    let all: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
    let groups = entail_verify::groups(&definitions, &kinds, &all);
    let ontology = crate::ontology(&definitions, &refinements);
    let states = crate::states(&groups, &requirements);
    let named = |suffix: &str, drawn: Vec<(String, String)>| {
        let suffix = suffix.to_owned();
        drawn
            .into_iter()
            .map(move |(subject, text)| (format!("{subject}.{suffix}.d2"), text))
    };
    let mut written: Vec<(String, String)> =
        core::iter::once(("ontology.d2".to_string(), ontology))
            .chain(named("states", states))
            .collect();
    let Some((solver, bound)) = solve else {
        return Ok(written);
    };
    for (name, components, pins) in products(listed, &optional) {
        // As `entail verify` checks the product.
        let Scope {
            groups,
            members,
            formals,
            ..
        } = scope(&all, &groups, &kinds, &components, &pins);
        let members: Vec<(String, Formal)> = members
            .iter()
            .map(|&i| requirements[i].0.clone())
            .zip(formals.iter().cloned())
            .collect();
        let slots =
            entail_verify::slots(&kinds, &optional, &components, bound).map_err(|(a, b)| {
                format!(
                    "cannot draw `{a}` and `{b}` yet: each holds the other through a cycle of \
                     lists, and the solver numbers the slots of a kind that holds itself only"
                )
            })?;
        let steps = crate::steps(&groups, &members, |g, pair, event| {
            let found = entail_verify::can_move(
                &formals,
                &groups,
                g,
                pair,
                event,
                &components,
                &slots,
                &mut *solver,
            );
            match found {
                Ok(Move::Mismatch { .. }) => Err("the solver's answer and entail's evaluator \
                                                  disagree on a step, which is a bug in entail \
                                                  or the solver"
                    .to_string()),
                Ok(found) => Ok(found),
                Err(error) => Err(format!("cannot draw: {error}")),
            }
        })?;
        // A subject the product lacks has no states to draw there: an
        // object below a component it does not ship, or a kind no slot of
        // which can sit anywhere in it.
        let present = |subject: &String| {
            let shipped = optional
                .needs(subject)
                .iter()
                .all(|c| components.contains(c));
            shipped && (!kinds.held(subject) || slots.holdable(subject))
        };
        let steps = steps.into_iter().filter(|(subject, _)| present(subject));
        let suffix = match &name {
            Some(name) => format!("{name}.steps"),
            None => "steps".to_string(),
        };
        written.extend(named(&suffix, steps.collect()));
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use entail_verify::Answer;

    const ONTOLOGY: &str = "
        object T {
          mode = On | Off
          const market = EU | US
          on e()
          has d?: D
        }
        object D {
          light = Lit | Dark
          on g()
        }
    ";

    const T_SPEC: &str = "subject T
        requirement T-1 { when e the T shall be On }";

    const D_SPEC: &str = "subject D
        requirement D-1 { when g the D shall be Lit }";

    /// A solver that always answers `answer`, or fails when it is `None`.
    struct Always(Option<Answer>);

    impl Solver for Always {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone().ok_or("no z3")
        }
    }

    /// A solver that cannot decide, so every move is asked, counting the
    /// questions it is asked.
    struct Counted(usize);

    impl Solver for Counted {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0 += 1;
            Ok(Answer::Unknown)
        }
    }

    fn product(name: &str, components: &[&str]) -> Product {
        Product {
            name: name.to_string(),
            components: components.iter().map(|c| c.to_string()).collect(),
            pins: vec![],
        }
    }

    fn names(drawn: &[(String, String)]) -> Vec<&str> {
        drawn.iter().map(|(n, _)| n.as_str()).collect()
    }

    #[test]
    fn draws_the_ontology_and_each_subjects_states_from_every_file() {
        let texts = [ONTOLOGY, "", D_SPEC, T_SPEC];
        let drawn = diagrams::<Always>(&texts, &[], None).unwrap();
        assert_eq!(names(&drawn), ["ontology.d2", "D.states.d2", "T.states.d2"]);
        assert!(drawn[0].1.contains("\"D\""), "{}", drawn[0].1);
        assert!(drawn[2].1.contains("T-1"), "{}", drawn[2].1);
    }

    #[test]
    fn draws_steps_per_product_only_for_subjects_it_ships() {
        let texts = [ONTOLOGY, D_SPEC, T_SPEC];
        let mut unsat = Always(Some(Answer::Unsat));
        let drawn = diagrams(&texts, &[], Some((&mut unsat, 1))).unwrap();
        assert_eq!(
            names(&drawn)[3..],
            ["D.steps.d2", "T.steps.d2"],
            "with none listed, the product with every component"
        );
        let listed = [product("eu", &["D"]), product("bare", &[])];
        let drawn = diagrams(&texts, &listed, Some((&mut unsat, 1))).unwrap();
        assert_eq!(
            names(&drawn)[3..],
            ["D.eu.steps.d2", "T.eu.steps.d2", "T.bare.steps.d2"]
        );
    }

    #[test]
    fn a_product_asks_only_about_the_requirements_its_pins_keep() {
        let spec = "subject T
            requirement T-2 { where the T is EU when e the T shall be On }";
        let asked = |market: &str| {
            let mut pinned = product(market, &["D"]);
            pinned.pins = vec![("T".into(), "market".into(), market.into())];
            let mut counted = Counted(0);
            let drawn = diagrams(&[ONTOLOGY, spec], &[pinned], Some((&mut counted, 1))).unwrap();
            assert!(names(&drawn).contains(&format!("T.{market}.steps.d2").as_str()));
            counted.0
        };
        // In the US, `T-2` is not in the product, so no step asks about `e`.
        let (eu, us) = (asked("EU"), asked("US"));
        assert!(us < eu, "{us} questions in the US, {eu} in the EU");
    }

    #[test]
    fn a_kind_is_drawn_only_where_some_slot_can_hold_it() {
        let ontology = "
            object T { has items: Item[] }
            object Item {
              seen = New | Old
              on look()
            }
        ";
        let spec = "subject Item
            requirement I-1 { when look the Item shall be Old }";
        let steps = |bound: usize| {
            let solve = Some((&mut Always(Some(Answer::Unsat)), bound));
            let drawn = diagrams(&[ontology, spec], &[], solve).unwrap();
            names(&drawn).contains(&"Item.steps.d2")
        };
        assert!(steps(1));
        assert!(!steps(0), "with no slots, no instance of `Item`");
    }

    #[test]
    fn a_failing_or_wrong_solver_stops_the_drawing() {
        let texts = [ONTOLOGY, T_SPEC];
        let failed = diagrams(&texts, &[], Some((&mut Always(None), 1)));
        assert_eq!(failed, Err("cannot draw: no z3".to_string()));
        // No group holds a value, which no step allows.
        let mut wrong = Always(Some(Answer::Sat(vec![false; 4096])));
        let failed = diagrams(&texts, &[], Some((&mut wrong, 1))).unwrap_err();
        assert!(failed.contains("disagree"), "{failed}");
    }

    #[test]
    fn kinds_that_hold_each_other_cannot_be_drawn_yet() {
        let ontology = "
            object R { has xs: X[] }
            object X {
              has ys: Y[]
              on e()
              log()
            }
            object Y { has xs: X[] }
        ";
        let spec = "subject X
            requirement X-1 { when e the X shall log }";
        let failed = diagrams(
            &[ontology, spec],
            &[],
            Some((&mut Always(Some(Answer::Unsat)), 1)),
        );
        let failed = failed.unwrap_err();
        assert!(failed.starts_with("cannot draw `"), "{failed}");
    }
}
