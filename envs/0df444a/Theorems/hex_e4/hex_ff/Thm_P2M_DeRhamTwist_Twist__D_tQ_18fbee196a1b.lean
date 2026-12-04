-- Prove2me | Theorems.hex_e4.hex_ff.Thm_P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
-- name    : P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:56:43.058675+00:00
-- url     : https://prove2.me/theorems/e4ff47b4-47d8-5e02-80fe-4493bf96ad67
-- title:
--   P2 M De Rham Twist Twist  D t Q 18fbee196a1b: P2 M De Rham Twist Twist  D t Q 18fbee196a1b
-- statement:
--   The P2 M De Rham Twist Twist  D t Q 18fbee196a1b construction uses the P2 M De Rham Twist Twist  D t Q 18fbee196a1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamTwists/ContinuousCyclotomicCharacter.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamTwists/ContinuousCyclotomicCharacter.lean#L30-L35

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DeRhamTwist DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]

theorem P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    σD g (tQ l) = qQ l ((chi0 l g : ℤ_[l]) : ℚ_[l]) * tQ l := by sorry

alias «DeRhamTwist».«Twist».«σD_tQ» := P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
