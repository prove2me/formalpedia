-- Prove2me | Theorems.hex_e1.hex_2a.Thm_DiamondRigidity_pillar_b_gh_counting_core
-- name    : DiamondRigidity.pillar_b_gh_counting_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:38:04.167471+00:00
-- url     : https://prove2.me/theorems/e12a41df-658c-5f27-8302-fa5023594e66
-- title:
--   Pillar b gh counting core: **Pillar B Disjointness Arithmetic Core (Proposition `G(B) ∩ H(Y) = ∅` for `|F| ≤ n + 1`):**
-- statement:
--   **Pillar B Disjointness Arithmetic Core (Proposition `G(B) ∩ H(Y) = ∅` for `|F| ≤ n + 1`):**
--     Given finite sets `S1, S2` inside `F` with `|S1| + |S2| ≥ n + 2` and
--     `|S1 ∩ S2| ≤ 2`:
--     - if `|S1 ∩ S2| = 0`, `|S1 ∪ S2| ≥ n + 2`;
--     - if `|S1 ∩ S2| = 1` and at least one extra element (`P`, `X`, or `Q`) lies outside `S1 ∪ S2`,
--       then `|F| ≥ n + 2`;
--     - if `|S1 ∩ S2| = 2` and two distinct elements `Q ≠ X` both lie outside `S1 ∪ S2`,
--       then `|F| ≥ n + 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.pillar_b_gh_counting_core` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L592-L614

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.pillar_b_gh_counting_core (n s1 s2 inter extra fsize : Nat)
    (hsum : s1 + s2 ≥ n + 2)
    (hinter_le : inter ≤ 2)
    (hinter_le_sum : inter ≤ s1 + s2)
    (hextra : (inter = 1 → extra ≥ 1) ∧ (inter = 2 → extra ≥ 2))
    (hf : fsize ≥ (s1 + s2 - inter) + extra) :
    fsize ≥ n + 2 := by sorry
