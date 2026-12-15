-- Prove2me | Theorems.hex_ff.hex_94.Thm_GlobalTheory_LoopRowsByName_loopRows_of_rowsFinDim_alt
-- name    : GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:56:07.699755+00:00
-- url     : https://prove2.me/theorems/ff942ae6-8547-5607-9bdd-58e4cbc0333d
-- title:
--   Loop Rows By Name: loop Rows of rows Fin Dim alt
-- statement:
--   The Loop Rows By Name construction uses the loop Rows of rows Fin Dim alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LoopRowsOfRowsFinDim.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LoopRowsOfRowsFinDim.lean#L11-L16

import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_b2.hex_33.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TSelF
import Definitions.hex_1d.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RanksAndFrameOfTiedClass
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LoopRowsOfRowsFinDim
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
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.ThmSOwn
open GlobalTheory GlobalTheory.LoopRowsByName

theorem GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim_alt :
    Formalism.L2.SG.RowsDef.RowsFinDim → (∀ D : D7, RT.MassRatioUnderVolume D) → ∀ (𝒞 : FamClass), _root_.Formalism.L2.TwistSelection 𝒞 →
      ∀ sel : SSel 𝒞, (∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) → LoopRowS 3 𝒞 sel := by sorry
