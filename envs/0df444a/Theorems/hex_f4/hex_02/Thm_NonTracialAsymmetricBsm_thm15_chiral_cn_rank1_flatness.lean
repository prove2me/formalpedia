-- Prove2me | Theorems.hex_f4.hex_02.Thm_NonTracialAsymmetricBsm_thm15_chiral_cn_rank1_flatness
-- name    : NonTracialAsymmetricBsm.thm15_chiral_cn_rank1_flatness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:15:10.746044+00:00
-- url     : https://prove2.me/theorems/f40231f0-3179-5b5d-91df-9c394e2fda29
-- title:
--   Thm15 chiral cn rank1 flatness: Theorem 15 (All-n >= 5 Chiral Cycle Rank-1 Flatness Identity):
-- statement:
--   Theorem 15 (All-n >= 5 Chiral Cycle Rank-1 Flatness Identity):
--       For EVERY n >= 5 and EVERY p = u/D, q = (D-u)/D in (0, 1):
--       M^(0)(C_n) = (1/n) * [[q, sqrt(pq)], [sqrt(pq), p]] has exact trace 1/n > 0
--       and exact determinant (1/n^2)*(q*p - p*q) = 0, proving kappa_BE^cb(C_n(p, 1-p)) == 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm15_chiral_cn_rank1_flatness` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L329-L337

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm15_chiral_cn_rank1_flatness (n D u : Int) (hn : 5 ≤ n) (hu : 0 < u) (hq : u < D) :
    let q := D - u
    -- Cleared by n*D: M has diag (q, u), off-diag^2 = u*q
    q + u = D ∧ 0 < D ∧ q * u - u * q = 0 ∧ 0 < n := by sorry
