-- Prove2me | Theorems.hex_fb.hex_d2.Thm_GlobalTheory_SeeSawStep_perF_smul
-- name    : GlobalTheory.SeeSawStep.perF_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:13:20.029875+00:00
-- url     : https://prove2.me/theorems/fbd24357-8b90-5a63-a924-d4b1f8b542d2
-- title:
--   See Saw Step: per F smul
-- statement:
--   The See Saw Step construction uses the per F smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawDoubleStepLinearRelationsPeriods.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawDoubleStepLinearRelationsPeriods.lean#L58-L61

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLinearRelationDensityOfUnfoldingStepsStatement
import Definitions.hex_fa.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodLinearAndTranslationCombinationStatement
import Definitions.hex_1b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawPeriodsLinearRelationsDoubleStepStatement
import Definitions.hex_5f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealTranslationCuspFormMapsEqSmoothLinearMap
import Definitions.hex_14.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawDoubleStepLinearRelationsPeriods
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSawStep
variable {D : D7}

theorem GlobalTheory.SeeSawStep.perF_smul {c : Comm D} (tt : Tup c) (n ρ : ℕ) (h : n + 2 * ρ + 2 = D.R.m) (φ : tt.Ch n → GA D (c.X n) → ℂ) (b : ℂ)
    (f : GA D (c.V n) → ℂ) : tt.perF n ρ h φ (b • f) = b * tt.perF n ρ h φ f := by sorry
