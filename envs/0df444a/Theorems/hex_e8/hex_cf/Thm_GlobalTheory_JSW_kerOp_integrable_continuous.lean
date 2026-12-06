-- Prove2me | Theorems.hex_e8.hex_cf.Thm_GlobalTheory_JSW_kerOp_integrable_continuous
-- name    : GlobalTheory.JSW.kerOp_integrable_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:11.141713+00:00
-- url     : https://prove2.me/theorems/e8cf9913-3341-51a6-a3b3-ba08b8f213bb
-- title:
--   JSW: ker Op integrable continuous
-- statement:
--   The JSW construction uses the ker Op integrable continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KernelOperatorIntegrableContinuousSmooth.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KernelOperatorIntegrableContinuousSmooth.lean#L28-L46

import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_77.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.kerOp_integrable_continuous : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a, Continuous φ.1 →
    (∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C) →
      (∀ g, Integrable (fun x => k x * φ.1 (g * infGL E a (γ x))) ν) ∧ Continuous (kerOp ν k γ φ.1) := by sorry
