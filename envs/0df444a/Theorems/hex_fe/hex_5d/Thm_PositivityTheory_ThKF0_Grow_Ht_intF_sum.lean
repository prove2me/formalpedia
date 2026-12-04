-- Prove2me | Theorems.hex_fe.hex_5d.Thm_PositivityTheory_ThKF0_Grow_Ht_intF_sum
-- name    : PositivityTheory.ThKF0.Grow.Ht.intF_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:16.463713+00:00
-- url     : https://prove2.me/theorems/fe5d571f-1a82-570e-ab5c-2e59ae9beec5
-- title:
--   Ht: int F sum
-- statement:
--   The Ht construction uses the int F sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L82-L86

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.ThKF0.Grow.Ht.intF_sum {ι : Type} [Fintype ι] {a : ι → AF F} (h : ∀ i, IntF (a i)) : IntF (∑ i, a i) := by sorry
