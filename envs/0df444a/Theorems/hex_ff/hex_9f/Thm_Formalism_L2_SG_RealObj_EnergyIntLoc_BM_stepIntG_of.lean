-- Prove2me | Theorems.hex_ff.hex_9f.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_BM_stepIntG_of
-- name    : Formalism.L2.SG.RealObj.EnergyIntLoc.BM.stepIntG_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:20:11.899486+00:00
-- url     : https://prove2.me/theorems/ff9f7118-5b91-5a6f-ab4c-d7460d909dbb
-- title:
--   BM: step Int G of
-- statement:
--   The BM construction uses the step Int G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/StepIntGOf.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/StepIntGOf.lean#L166-L169

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_0f.hex_c4.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocDDQ
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Definitions.hex_a7.hex_85.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_StepIntGOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_f2.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_stepIntG_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
open Formalism.L2.SG.RealObj.EnergyIntLoc.BM
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyIntLoc.BM.stepIntG_of (hI : CompanionTheory.Lime.BM.Inputs2) (hRT : ReproTr) (hL2 : L2RightTranslation) (hGp : GapOfHyp)
    (hLF : ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (θ : ℝ) (C : Choice X θ), LocFactor C) :
    Formalism.L2.SG.RealObj.EnergyInt.StepIntG := by sorry
