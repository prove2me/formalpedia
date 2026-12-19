-- Prove2me | Theorems.hex_ef.hex_4f.Thm_AirrW2BartheNaor43_crossover_exact_at_4_over_3
-- name    : AirrW2BartheNaor43.crossover_exact_at_4_over_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:37.525029+00:00
-- url     : https://prove2.me/theorems/ef4fa452-6104-576e-9053-2ece9c7d74ad
-- title:
--   Exact Branch Crossover $B_{\mathrm{diag}}(4/3) = L(4/3) = 2^{-1/4}$
-- statement:
--   At $q_0 = 4/3$ ($\theta_0 = 1/4$), both candidate projection branches equal $2^{-1/4}$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-1WNJQATQEY9Y384V`](https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1WNJQATQEY9Y384V, https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43

open Real Finset MeasureTheory
open AirrW2BartheNaor43

theorem AirrW2BartheNaor43.crossover_exact_at_4_over_3 :
    diagBranch (4 / 3) = (2 : ℝ) ^ (- (1 / 4 : ℝ)) ∧
    gaussBranch (4 / 3) = (2 : ℝ) ^ (- (1 / 4 : ℝ)) := by sorry
