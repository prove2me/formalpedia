-- Prove2me | Theorems.hex_f2.hex_40.Thm_NonTracialAsymmetricBsm_thm21_wf4_14d_scalars_and_coherence
-- name    : NonTracialAsymmetricBsm.thm21_wf4_14d_scalars_and_coherence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:49.841339+00:00
-- url     : https://prove2.me/theorems/f240578c-bb8b-5f72-b726-77a1776f9843
-- title:
--   Thm21 wf4 14d scalars and coherence: Theorem 21 (Exact 14D Scalar Eigenvalues of G_RG(F_4; al, be) Positivity):
-- statement:
--   Theorem 21 (Exact 14D Scalar Eigenvalues of G_RG(F_4; al, be) Positivity):
--       For ALL al > 0, be > 0, the 3D L-irrep (12*al*be + 20*al + 19)/4 > 0
--       and the 1D L-irrep 3*(4*al*be + 8*al + 9)/4 > 0, while the 1x1 coherence scalar
--       6 + 9*be - 3*al turns strictly negative iff al > 2 + 3*be.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm21_wf4_14d_scalars_and_coherence` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L447-L456

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm21_wf4_14d_scalars_and_coherence (al be : Int) (hal : 0 ≤ al) (hbe : 0 ≤ be) :
    0 < 12 * (al * be) + 20 * al + 19 ∧
    0 < 3 * (4 * (al * be) + 8 * al + 9) ∧
    (6 + 9 * be - 3 * al < 0 ↔ 2 + 3 * be < al) := by sorry
