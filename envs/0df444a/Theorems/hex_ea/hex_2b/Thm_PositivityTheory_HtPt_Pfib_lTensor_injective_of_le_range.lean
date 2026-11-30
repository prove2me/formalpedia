-- Prove2me | Theorems.hex_ea.hex_2b.Thm_PositivityTheory_HtPt_Pfib_lTensor_injective_of_le_range
-- name    : PositivityTheory.HtPt.Pfib.lTensor_injective_of_le_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:39:44.054518+00:00
-- url     : https://prove2.me/theorems/ea2b28a9-797c-4e57-99df-026641f49c14
-- title:
--   Pfib: l Tensor injective of le range
-- statement:
--   The Pfib construction uses the l Tensor injective of le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PfibRing.lean#L84-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PfibRing.lean#L84-L102

import Mathlib
import Definitions.hex_f5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqBotOfFlatQuotientOfMapMaximalIdeal
import Definitions.hex_60.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfibRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pfib
open GlobalTheory.LocalFlat
variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

theorem PositivityTheory.HtPt.Pfib.lTensor_injective_of_le_range {I : Ideal A} (hrel : RelationsLift I M)
    (hI : Function.Injective (I.subtype.lTensor M)) {F : Type} [AddCommGroup F] [Module A F]
    (f : F →ₗ[A] A) (hf : Function.Injective f) (hle : I ≤ range f) :
    Function.Injective (f.lTensor M) := by sorry
