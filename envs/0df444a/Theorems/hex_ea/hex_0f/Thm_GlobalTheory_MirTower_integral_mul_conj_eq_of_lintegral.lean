-- Prove2me | Theorems.hex_ea.hex_0f.Thm_GlobalTheory_MirTower_integral_mul_conj_eq_of_lintegral
-- name    : GlobalTheory.MirTower.integral_mul_conj_eq_of_lintegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:02.804513+00:00
-- url     : https://prove2.me/theorems/ea0fd5ea-da22-5dc7-a565-7975c7ddcde4
-- title:
--   Mir Tower: integral mul conj eq of lintegral
-- statement:
--   The Mir Tower construction uses the integral mul conj eq of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralMulConjEqOfLintegral.lean#L54-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralMulConjEqOfLintegral.lean#L54-L87

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.MirTower
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem GlobalTheory.MirTower.integral_mul_conj_eq_of_lintegral {μ : Measure X} {ν : Measure Y} {f f' : X → ℂ} {h h' : Y → ℂ}
    (hf : Measurable f) (hf' : Measurable f') (hh : Measurable h) (hh' : Measurable h')
    {v : X → ℝ≥0} {w : Y → ℝ≥0} (hv : Measurable v) (hw : Measurable w)
    (H : ∀ c d : ℂ, ∫⁻ x, ‖c * f x + d * f' x‖ₑ ^ 2 * v x ∂μ = ∫⁻ y, ‖c * h y + d * h' y‖ₑ ^ 2 * w y ∂ν)
    (h1 : ∫⁻ x, ‖f x‖ₑ ^ 2 * v x ∂μ ≠ ⊤) (h2 : ∫⁻ x, ‖f' x‖ₑ ^ 2 * v x ∂μ ≠ ⊤) :
    Integrable (fun x => f x * conj (f' x) * (v x : ℝ)) μ ∧ Integrable (fun y => h y * conj (h' y) * (w y : ℝ)) ν ∧
      ∫ x, f x * conj (f' x) * (v x : ℝ) ∂μ = ∫ y, h y * conj (h' y) * (w y : ℝ) ∂ν := by sorry
