-- Prove2me | Theorems.hex_ef.hex_7f.Thm_PositivityTheory_ThKEst_Sq_res_div
-- name    : PositivityTheory.ThKEst.Sq.res_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:04.724103+00:00
-- url     : https://prove2.me/theorems/ef7f3d19-c516-5310-8572-6f8f8c555b74
-- title:
--   Sq: res div
-- statement:
--   The Sq construction uses the res div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/TriplePairHolds.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/TriplePairHolds.lean#L14-L19

import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Definitions.hex_10.hex_ef.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_TriplePairHolds
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKEst.Sq.res_div {K : Subgroup (AF F)ˣ} {χ₁ χ₂ : Chr F E} {a b n : ℕ} (h₁ : ResEtaPow K χ₁ a) (h₂ : ResEtaPow K χ₂ b)
    (he : Even (a + b)) (hn : Even n) : ResEtaPow K (χ₁ / χ₂) n := by sorry
