-- Prove2me | Theorems.hex_fe.hex_eb.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateKinkV1
-- name    : Kyprianou.Ch09.B1.sourceRussianCandidateKinkV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:30:06.615654+00:00
-- url     : https://prove2.me/theorems/feeba5c9-4090-5024-b1d6-02b8f05693f3
-- title:
--   One-sided derivatives of the Russian candidate
-- statement:
--   For positive discount and drift, the Russian scale candidate fits continuously at any proposed threshold z. Its left derivative is its right derivative minus (q/d)e^z if W(0)=1/d; it does not exhibit smooth fit.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

open Kyprianou.Ch09.B1

/-- The exact Russian candidate fits continuously and has the one-sided
derivative jump from Chapter 9. The boundary calculation only needs the
local scale function, not a verification theorem for the stopping problem. -/

theorem Kyprianou.Ch09.B1.sourceRussianCandidateKinkV1 (q d z : ℝ) (W : ℝ → ℝ) (hq : 0 < q) (hd : 0 < d)
    (hWneg : ∀ u < 0, W u = 0)
    (hWcont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 1 / d) :
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z - x)
    ContinuousAt v z ∧ DifferentiableWithinAt ℝ v (Iic z) z ∧
      DifferentiableWithinAt ℝ v (Ici z) z ∧
      derivWithin v (Iic z) z = derivWithin v (Ici z) z - q / d * Real.exp z ∧
      ¬ SmoothFitAt v z := by sorry
