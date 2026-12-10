-- Prove2me | Theorems.hex_f6.hex_dd.Thm_ProjectiveCayleyBacharachRicci_canonical_edge_involution_iff
-- name    : ProjectiveCayleyBacharachRicci.canonical_edge_involution_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:53.194201+00:00
-- url     : https://prove2.me/theorems/f6dd93dc-5baf-57fd-944b-e64b91efe504
-- title:
--   Canonical edge involution iff: Theorem 8 (Scalar Core of Canonical Edge-Matrix Involution Criterion):
-- statement:
--   Theorem 8 (Scalar Core of Canonical Edge-Matrix Involution Criterion):
--       Factors `jj^2 = ji^2` as `(jj - ji)(jj + ji) = 0`, capturing the scalar core of
--       `(J_i^{-1} J_j)^2 = I_r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.canonical_edge_involution_iff` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L155-L162

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.canonical_edge_involution_iff (ji jj : Int) :
    jj * jj = ji * ji ↔ (jj - ji) * (jj + ji) = 0 := by sorry
