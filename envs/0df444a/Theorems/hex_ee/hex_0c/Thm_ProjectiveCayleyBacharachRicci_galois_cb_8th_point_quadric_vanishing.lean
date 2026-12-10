-- Prove2me | Theorems.hex_ee.hex_0c.Thm_ProjectiveCayleyBacharachRicci_galois_cb_8th_point_quadric_vanishing
-- name    : ProjectiveCayleyBacharachRicci.galois_cb_8th_point_quadric_vanishing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:29.76425+00:00
-- url     : https://prove2.me/theorems/ee0c9f0a-7d40-5c3d-b362-298918891baf
-- title:
--   Galois cb 8th point quadric vanishing: Theorem 5 (Exact Homogeneous Quadric Vanishing of All 8 Points of `V_CB`, Including the 8th Point):
-- statement:
--   Theorem 5 (Exact Homogeneous Quadric Vanishing of All 8 Points of `V_CB`, Including the 8th Point):
--       Certifies over `Int` that `vcbF1`, `vcbF2`, and `vcbF3` vanish simultaneously on all 7 base
--       integer points AND on the cleared-denominator 8th Galois-rational point `(3213, 119, 756, 3629)`
--       with `3629 > 0` and exact reduced-fraction coprimality.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.galois_cb_8th_point_quadric_vanishing` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L111-L125

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.galois_cb_8th_point_quadric_vanishing :
    (vcbF1 0 0 0 1 = 0 ∧ vcbF2 0 0 0 1 = 0 ∧ vcbF3 0 0 0 1 = 0) ∧
    (vcbF1 1 0 0 1 = 0 ∧ vcbF2 1 0 0 1 = 0 ∧ vcbF3 1 0 0 1 = 0) ∧
    (vcbF1 0 1 0 1 = 0 ∧ vcbF2 0 1 0 1 = 0 ∧ vcbF3 0 1 0 1 = 0) ∧
    (vcbF1 0 0 1 1 = 0 ∧ vcbF2 0 0 1 1 = 0 ∧ vcbF3 0 0 1 1 = 0) ∧
    (vcbF1 1 1 1 1 = 0 ∧ vcbF2 1 1 1 1 = 0 ∧ vcbF3 1 1 1 1 = 0) ∧
    (vcbF1 2 1 (-1) 1 = 0 ∧ vcbF2 2 1 (-1) 1 = 0 ∧ vcbF3 2 1 (-1) 1 = 0) ∧
    (vcbF1 (-1) 2 3 1 = 0 ∧ vcbF2 (-1) 2 3 1 = 0 ∧ vcbF3 (-1) 2 3 1 = 0) ∧
    (vcbF1 3213 119 756 3629 = 0 ∧ vcbF2 3213 119 756 3629 = 0 ∧ vcbF3 3213 119 756 3629 = 0) ∧
    (0 < (3629 : Nat) ∧ Nat.gcd 3213 3629 = 1 ∧ Nat.gcd 119 3629 = 1 ∧ Nat.gcd 756 3629 = 1) := by sorry
