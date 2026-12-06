-- Prove2me | Theorems.hex_fc.hex_9e.Thm_PositivityTheory_ThKCT_Ad_norm_le_sum
-- name    : PositivityTheory.ThKCT.Ad.norm_le_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:38:28.690587+00:00
-- url     : https://prove2.me/theorems/fc9e8e30-15b1-50b6-bbf0-aa5a029253a7
-- title:
--   Ad: norm le sum
-- statement:
--   The Ad construction uses the norm le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormLeSum.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormLeSum.lean#L16-L18

import Definitions.hex_af.hex_c1.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceAd
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_66.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_NormLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Arch PositivityTheory.ThKCT.Ad
open PositivityTheory.ThKCT.Ad
variable {F : Type} [Field F] [NumberField F] {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]

theorem PositivityTheory.ThKCT.Ad.norm_le_sum (x : mixedSpace F) : ‖x‖ ≤ ∑ w : InfinitePlace F, normAtPlace w x := by sorry
