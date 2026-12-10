-- Prove2me | Theorems.hex_fe.hex_3d.Thm_GlobalTheory_ranks_and_frame_of_tied_class
-- name    : GlobalTheory.ranks_and_frame_of_tied_class
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:24:29.771309+00:00
-- url     : https://prove2.me/theorems/fe3d3d7b-6e8d-5ac4-8402-1061067030a9
-- title:
--   Global Theory: ranks and frame of tied class
-- statement:
--   The Global Theory construction uses the ranks and frame of tied class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RanksFramesClosed.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RanksFramesClosed.lean#L13-L20

import Mathlib
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_d1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExactRanksAlongTiedFamily
import Definitions.hex_c1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TFrameOfRanksRowThree
import Definitions.hex_ff.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesClosed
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
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory

theorem GlobalTheory.ranks_and_frame_of_tied_class : (∀ D : D7, RT.MassRatioUnderVolume D) → ∀ (𝒞 : FamClass), Formalism.L2.TSel 𝒞 →
    (Closed 𝒞 fun Fm _ => PX.RanksF Fm 3 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu) ∧
      Closed 𝒞 fun Fm _ => PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu 3 := by sorry
