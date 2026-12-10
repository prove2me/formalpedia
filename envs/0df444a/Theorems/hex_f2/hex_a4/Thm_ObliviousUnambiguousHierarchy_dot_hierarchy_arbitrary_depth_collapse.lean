-- Prove2me | Theorems.hex_f2.hex_a4.Thm_ObliviousUnambiguousHierarchy_dot_hierarchy_arbitrary_depth_collapse
-- name    : ObliviousUnambiguousHierarchy.dot_hierarchy_arbitrary_depth_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:37:09.375287+00:00
-- url     : https://prove2.me/theorems/f2a4bf1c-0786-5457-9e7a-802f2ae1fdde
-- title:
--   Dot hierarchy arbitrary depth collapse: Theorem 2.1(iv): Arbitrary-depth alternating dot-operator hierarchy collapse on real languages!
-- statement:
--   Theorem 2.1(iv): Arbitrary-depth alternating dot-operator hierarchy collapse on real languages!
--       For ANY finite quantifier list `qs : List Bool` and ANY starting class `C ⊆ OUP ∪ co-OUP`,
--       every language `L ∈ DotChainPos B qs C` lies in `OUP ∪ co-OUP` — and specifically in `OUP`
--       whenever `qs = true :: _`, and in `co-OUP` whenever `qs = false :: _`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.dot_hierarchy_arbitrary_depth_collapse` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L339-L374

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.dot_hierarchy_arbitrary_depth_collapse (B : VerifierBase) (C : Lang → Prop)
    (hBase : ∀ L, C L → InOUP B L ∨ InCoOUP B L) :
    ∀ (qs : List Bool) (L : Lang),
      DotChainPos B qs C L →
        (InOUP B L ∨ InCoOUP B L) ∧
        (∀ rest, qs = true :: rest → InOUP B L) ∧
        (∀ rest, qs = false :: rest → InCoOUP B L) := by sorry
