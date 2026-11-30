-- Prove2me | Theorems.hex_e3.hex_1a.Thm_LeastSquares_Z_supremum_lipschitz
-- name    : LeastSquares.Z_supremum_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:27.481915+00:00
-- url     : https://prove2.me/theorems/e31a08f5-a121-518c-af39-d05038399f91
-- title:
--   Least Squares: Z supremum lipschitz
-- statement:
--   Z(u) is Lipschitz with constant σu/√n w.r.t. L2 norm.
--
--   Z(u) is a supremum of linear functions ⟨a_g, w⟩ with ‖a_g‖₂ ≤ σu/√n.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L105-L349
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L105-L349

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.Z_supremum_lipschitz (hn : 0 < n) (σ u : ℝ) (hσ : 0 < σ) (hu : 0 < u)
    (H : Set (X → ℝ)) (x : Fin n → X)
    (hne : (empiricalSphere n H u x).Nonempty)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ g ∈ empiricalSphere n H u x, y = |σ / n * ∑ i, w i * g (x i)|}) :
    LipschitzWith (Real.toNNReal (σ * u / Real.sqrt n))
      (Z_supremum n σ H u x ∘ (EuclideanSpace.equiv (Fin n) ℝ)) := by sorry
