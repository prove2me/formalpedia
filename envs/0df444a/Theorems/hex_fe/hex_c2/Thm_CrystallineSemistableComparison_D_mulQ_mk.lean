-- Prove2me | Theorems.hex_fe.hex_c2.Thm_CrystallineSemistableComparison_D_mulQ_mk
-- name    : CrystallineSemistableComparison.D.mulQ_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:35.782166+00:00
-- url     : https://prove2.me/theorems/fec20be3-92d7-46e3-a512-ea42f7991a48
-- title:
--   D: mul Q mk
-- statement:
--   The D construction uses the mul Q mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/MulQExact.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/MulQExact.lean#L21-L22

import Mathlib
import Definitions.hex_8e.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_MulQExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {U : Type} [CommRing U]

theorem CrystallineSemistableComparison.D.mulQ_mk (a : U) (n : ℕ) (x : U) :
    mulQ a n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a ^ n * x) := by sorry
