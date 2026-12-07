-- Prove2me | Theorems.hex_e9.hex_fa.Thm_PositivityTheory_ThKG_Loc_locB_of
-- name    : PositivityTheory.ThKG.Loc.locB_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:51.35037+00:00
-- url     : https://prove2.me/theorems/e9faf924-cb98-5460-8868-73fb23d91c61
-- title:
--   Loc: loc B of
-- statement:
--   The Loc construction uses the loc B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/LocBOf.lean#L17-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/LocBOf.lean#L17-L249

import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Definitions.hex_87.hex_d6.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocBOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical

theorem PositivityTheory.ThKG.Loc.locB_of (H : Hyp) (J : Hyp2) (hC : ConeFacB) (hS : StdB) : LocB' := by sorry
