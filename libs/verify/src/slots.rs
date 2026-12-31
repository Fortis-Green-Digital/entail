//! Where `verify` lets each kind's instances sit: a fixed number of slots
//! per kind, each absent or in one list of a parent.
//!
//! A kind that contains itself, as a folder holds folders, numbers its
//! slots parents first: `Folder 2` may sit in `Folder 1` but not the other
//! way round, which rules out cycles while every tree of up to that many
//! folders still has a place. A kind held by another kind may sit in any
//! slot of it, so a file may sit in any folder. Kinds that hold each other
//! through a cycle of lists, as an `A` holding `B`s that hold `A`s, would
//! need one numbering across them, which this does not have, so [`slots`]
//! refuses them.
//!
//! The layout is a product's: a list of an optional component the product
//! lacks holds nothing, so a slot may sit only where the product has its
//! owner, and a kind with no slot that can sit anywhere has no instances
//! in it.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Parent, instance};
use crate::groups::Optional;
use crate::kinds::Kinds;

/// Each kind's slots, and where each may sit, as [`slots`] lays them out.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slots {
    /// Each kind's slots, in order, by its name: for each, the parents it
    /// may have.
    kinds: BTreeMap<String, Vec<Vec<Parent>>>,
    /// The kind and index of each slot, by its instance's name.
    names: BTreeMap<String, (String, usize)>,
    /// For each slot of each kind, whether it can be present: whether
    /// some parent it may have can be.
    placeable: BTreeMap<String, Vec<bool>>,
}

impl Slots {
    /// Each kind, sorted, with its number of slots.
    pub fn kinds(&self) -> impl Iterator<Item = (&String, usize)> {
        self.kinds.iter().map(|(kind, slots)| (kind, slots.len()))
    }

    /// Whether `name` is a kind.
    pub fn is_kind(&self, name: &str) -> bool {
        self.kinds.contains_key(name)
    }

    /// How many slots `kind` has: none when it is not a kind.
    pub fn count(&self, kind: &str) -> usize {
        self.kinds.get(kind).map_or(0, Vec::len)
    }

    /// The parents slot `index` of `kind` may have.
    pub fn parents(&self, kind: &str, index: usize) -> &[Parent] {
        let slots = self.kinds.get(kind).map_or(&[][..], Vec::as_slice);
        slots.get(index).map_or(&[][..], Vec::as_slice)
    }

    /// The kind and index of the slot `name` names, if it names one.
    pub fn slot(&self, name: &str) -> Option<(&str, usize)> {
        self.names.get(name).map(|(kind, i)| (kind.as_str(), *i))
    }

    /// Whether some slot of `kind` can be present in the product.
    pub fn holdable(&self, kind: &str) -> bool {
        let slots = self.placeable.get(kind).into_iter().flatten();
        slots.copied().any(|placed| placed)
    }
}

/// The slots of every kind `kinds` gives, `n` each, in a product with
/// `components` of `optional`'s; or, when kinds hold each other through a
/// cycle of lists, two of the cycle's, sorted.
pub fn slots(
    kinds: &Kinds,
    optional: &Optional,
    components: &BTreeSet<String>,
    n: usize,
) -> Result<Slots, (String, String)> {
    // Each kind's holders other than itself, and the kinds each holds.
    let mut holders: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (owner, _, held) in kinds.lists() {
        for kind in held {
            let entry = holders.entry(kind.as_str()).or_default();
            if kind != owner {
                entry.insert(owner.as_str());
            }
        }
    }
    // Kinds in an order where each comes after the kinds that hold it,
    // found by taking a kind once every kind that holds it is taken. What
    // is never taken holds itself through another kind.
    let mut order: Vec<&str> = Vec::new();
    let mut taken: BTreeSet<&str> = BTreeSet::new();
    for _ in 0..holders.len() {
        let ready = holders.iter().find(|(kind, by)| {
            !taken.contains(*kind)
                && by
                    .iter()
                    .all(|o| taken.contains(o) || !holders.contains_key(o))
        });
        let Some((&kind, _)) = ready else {
            break;
        };
        taken.insert(kind);
        order.push(kind);
    }
    // Each kind left has a holder left, so a walk up through them reaches
    // a cycle within as many steps as there are kinds left.
    let left = |kind: &str| {
        let by = holders.get(kind).into_iter().flatten();
        by.copied()
            .find(|o| holders.contains_key(o) && !taken.contains(o))
    };
    if let Some(&start) = holders.keys().find(|kind| !taken.contains(*kind)) {
        let mut at = start;
        for _ in 0..holders.len() {
            at = left(at).unwrap_or(at);
        }
        let by = left(at).unwrap_or(at);
        return Err((String::from(by.min(at)), String::from(by.max(at))));
    }
    // A single object is in the product when every optional component at
    // or above it is.
    let shipped = |owner: &str| optional.needs(owner).iter().all(|c| components.contains(c));
    let mut found = Slots::default();
    for &kind in &order {
        let mut slots = Vec::new();
        let mut placeable = Vec::new();
        for i in 0..n {
            let mut parents = Vec::new();
            let mut can = false;
            for (owner, list, held) in kinds.lists() {
                if !held.iter().any(|k| k == kind) {
                    continue;
                }
                let at = |owner: String| Parent {
                    owner,
                    list: list.clone(),
                };
                if owner == kind {
                    can |= placeable[..i].contains(&true);
                    parents.extend((0..i).map(|j| at(instance(kind, j))));
                } else if let Some(theirs) = found.placeable.get(owner.as_str()) {
                    // A kind earlier in the order.
                    can |= theirs.contains(&true);
                    parents.extend((0..n).map(|j| at(instance(owner, j))));
                } else if shipped(owner) {
                    can = true;
                    parents.push(at(owner.clone()));
                }
            }
            found
                .names
                .insert(instance(kind, i), (String::from(kind), i));
            slots.push(parents);
            placeable.push(can);
        }
        found.kinds.insert(String::from(kind), slots);
        found.placeable.insert(String::from(kind), placeable);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    fn parsed(src: &str, n: usize) -> Result<Slots, (String, String)> {
        shipping(src, &[], n)
    }

    /// The layout of `src`'s kinds in a product with `components`.
    fn shipping(src: &str, components: &[&str], n: usize) -> Result<Slots, (String, String)> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let optional = crate::optional(&spec.definitions);
        let components = components.iter().map(|c| c.to_string()).collect();
        slots(&kinds, &optional, &components, n)
    }

    fn at(owner: &str, list: &str) -> Parent {
        Parent {
            owner: owner.to_string(),
            list: list.to_string(),
        }
    }

    #[test]
    fn numbers_a_kind_that_holds_itself_parents_first() {
        let slots = parsed(
            "union Item = Folder | File\n\
             object Drive { has items: Item[] }\n\
             object Folder { has items: Item[]\n has archived: File[] }\n\
             object File { }\nobject Car { }",
            3,
        )
        .unwrap();
        let kinds: Vec<(&String, usize)> = slots.kinds().collect();
        assert_eq!(
            kinds,
            [(&"File".to_string(), 3), (&"Folder".to_string(), 3)]
        );
        assert!(slots.is_kind("File") && !slots.is_kind("Drive") && !slots.is_kind("Car"));
        assert_eq!(slots.count("Folder"), 3);
        assert_eq!(slots.count("Car"), 0);
        // A folder sits in the drive or a folder numbered lower.
        assert_eq!(slots.parents("Folder", 0), [at("Drive", "items")]);
        assert_eq!(
            slots.parents("Folder", 2),
            [
                at("Drive", "items"),
                at("Folder 1", "items"),
                at("Folder 2", "items")
            ]
        );
        // A file sits in the drive or in any list of any folder.
        let file: Vec<Parent> = ["Folder 1", "Folder 2", "Folder 3"]
            .iter()
            .flat_map(|f| [at(f, "items"), at(f, "archived")])
            .collect();
        let mut expected = Vec::from([at("Drive", "items")]);
        expected.extend(file.iter().filter(|p| p.list == "items").cloned());
        expected.extend(file.iter().filter(|p| p.list == "archived").cloned());
        assert_eq!(slots.parents("File", 0), expected);
        assert_eq!(slots.parents("File", 3), []);
        assert_eq!(slots.slot("File 2"), Some(("File", 1)));
        assert_eq!(slots.slot("File 4"), None);
        assert_eq!(slots.slot("Drive"), None);
    }

    #[test]
    fn a_list_of_a_component_the_product_lacks_holds_nothing() {
        let src = "object T { has display?: Display\n has panel: Panel }\n\
                   object Display { has light?: Light\n has buttons: Button[] }\n\
                   object Light { has keys: Key[]\n has buttons: Button[] }\n\
                   object Panel { has keys: Key[] }\n\
                   object Button { has marks: Mark[] }\nobject Key { }\nobject Mark { }";
        let plain = shipping(src, &[], 1).unwrap();
        assert_eq!(plain.parents("Key", 0), [at("Panel", "keys")]);
        assert_eq!(plain.parents("Button", 0), []);
        assert_eq!(plain.parents("Mark", 0), [at("Button 1", "marks")]);
        for (kind, holdable) in [("Key", true), ("Button", false), ("Mark", false)] {
            assert_eq!(plain.holdable(kind), holdable, "{kind}");
        }
        assert!(!plain.holdable("Ghost"));
        // A Light needs the Display above it too.
        let light = shipping(src, &["Light"], 1).unwrap();
        assert!(!light.holdable("Button"));
        let both = shipping(src, &["Display", "Light"], 1).unwrap();
        assert_eq!(
            both.parents("Button", 0),
            [at("Display", "buttons"), at("Light", "buttons")]
        );
        assert!(both.holdable("Button") && both.holdable("Mark"));
        // A kind that only holds itself has no slot that can sit anywhere.
        let alone = parsed("object Folder { has items: Folder[] }", 2).unwrap();
        assert_eq!(alone.count("Folder"), 2);
        assert!(!alone.holdable("Folder"));
        // Its first slot is the only one with no lower slot to sit in.
        let rooted = parsed(
            "object Drive { has items: Folder[] }\nobject Folder { has items: Folder[] }",
            2,
        )
        .unwrap();
        assert!(rooted.holdable("Folder"));
    }

    #[test]
    fn refuses_kinds_that_hold_each_other() {
        let found = parsed(
            "object Root { has aa: A[] }\nobject A { has b: B[] }\nobject B { has aa: A[] }",
            2,
        );
        assert_eq!(found, Err(("A".to_string(), "B".to_string())));
        // A kind below them is not to blame, and a longer cycle names two
        // of its kinds.
        let found = parsed(
            "object Root { has y: Y[] }\nobject Y { has z: Z[]\n has aa: A[] }\n\
             object Z { has y: Y[] }\nobject A { }",
            2,
        );
        assert_eq!(found, Err(("Y".to_string(), "Z".to_string())));
        let found = parsed(
            "object Root { has aa: A[] }\nobject A { has b: B[] }\n\
             object B { has c: C[] }\nobject C { has aa: A[] }",
            1,
        );
        assert!(matches!(&found, Err((a, c)) if a < c), "{found:?}");
    }
}
