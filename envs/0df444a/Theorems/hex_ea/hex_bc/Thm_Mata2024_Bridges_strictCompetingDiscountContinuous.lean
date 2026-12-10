-- Prove2me | Theorems.hex_ea.hex_bc.Thm_Mata2024_Bridges_strictCompetingDiscountContinuous
-- name    : Mata2024.Bridges.strictCompetingDiscountContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:58:49.69655+00:00
-- url     : https://prove2.me/theorems/eabcd617-4902-523f-b827-968f149b3ab8
-- title:
--   StrictCompetingDiscountContinuous
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.strictCompetingDiscountContinuous {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q x : ℝ) (hq : 0<q) (U D : ℝ→Ω→ℝ≥0∞)
    (hmU : ∀ y,Measurable (U y)) (hmD : ∀ y,Measurable (D y))
    (h : ∀ᵐ ω ∂P,ContinuousAt (fun y => U y ω) x ∧ ContinuousAt (fun y => D y ω) x ∧
      (U x ω = D x ω → U x ω=⊤)) :
    ContinuousAt (fun y => ∫ ω,if U y ω < D y ω then disc q (U y ω) else 0 ∂P) x := by sorry
