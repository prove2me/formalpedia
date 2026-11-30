-- Prove2me | Theorems.hex_e4.hex_aa.Thm_LevyStochCalc_Brownian_Ito_SimplePredictable_refine_eval
-- name    : LevyStochCalc.Brownian.Ito.SimplePredictable.refine_eval
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T07:55:29.003742+00:00
-- url     : https://prove2.me/theorems/e4aac6b3-5b9f-45a4-a950-319eb357e860
-- title:
--   refine eval
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.SimplePredictable.refine_eval` is extracted from `LevyStochCalc.Brownian.SimplePredictableRefineInvariance`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_41.hex_2d.Def_LevyStochCalc_Brownian_SimplePredictableRefineInvariance_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Refinement of a simple predictable integrand

Refining a `SimplePredictable Ω T` onto a finer partition
(`SimplePredictable.refine`), the pointwise description of the refined
integrand (`SimplePredictable.refine_eval`), and the invariance of the simple
stochastic integral under such a refinement
(`SimplePredictable.simpleIntegral_refine`), obtained by telescoping the driving
increments over each fiber of the refining index map.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.LevyStochCalc.Brownian.Ito.SimplePredictable.refine_eval
    {T : ℝ} (H : SimplePredictable Ω T)
    (M : ℕ) (π' : Fin (M + 1) → ℝ)
    (h_zero : π' 0 = 0)
    (h_last : π' (Fin.last M) = H.partition (Fin.last H.N))
    (h_strictMono : StrictMono π')
    (idxMap : Fin M → Fin H.N)
    (h_idx_le : ∀ j : Fin M, H.partition (idxMap j).castSucc ≤ π' j.castSucc)
    (h_idx_ge : ∀ j : Fin M, π' j.succ ≤ H.partition (idxMap j).succ)
    (s : ℝ) (ω : Ω) :
    (H.refine M π' h_zero h_last h_strictMono idxMap h_idx_le h_idx_ge).eval s ω
      = H.eval s ω := by sorry
