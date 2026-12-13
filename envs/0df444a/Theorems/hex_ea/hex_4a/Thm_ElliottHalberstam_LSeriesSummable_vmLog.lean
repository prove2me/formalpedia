-- Prove2me | Theorems.hex_ea.hex_4a.Thm_ElliottHalberstam_LSeriesSummable_vmLog
-- name    : ElliottHalberstam.LSeriesSummable_vmLog
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.690997+00:00
-- url     : https://prove2.me/theorems/ea4ab263-7090-5e74-b376-6f108a095296
-- title:
--   Absolute convergence of Σ χ(n)Λ(n)(log n)^k n^(−s)
-- statement:
--   For $k \in \mathbb N$, a Dirichlet character $\chi$ and $\operatorname{Re} s > 1$, the Dirichlet series $\sum_n \chi(n)\Lambda(n)(\log n)^k n^{-s}$ converges absolutely.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/SmoothedSums.lean#L33-L43

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.LSeriesSummable_vmLog (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (vmLog k χ) s := by sorry
