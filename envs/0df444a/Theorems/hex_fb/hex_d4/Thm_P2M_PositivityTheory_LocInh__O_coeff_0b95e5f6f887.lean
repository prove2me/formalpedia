-- Prove2me | Theorems.hex_fb.hex_d4.Thm_P2M_PositivityTheory_LocInh__O_coeff_0b95e5f6f887
-- name    : P2M_PositivityTheory_LocInh__O_coeff_0b95e5f6f887
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:19.226347+00:00
-- url     : https://prove2.me/theorems/fbd4fcee-ed27-570d-a374-61102326f7e5
-- title:
--   P2 M Positivity Theory Loc Inh  O coeff 0b95e5f6f887: P2 M Positivity Theory Loc Inh  O coeff 0b95e5f6f887
-- statement:
--   The P2 M Positivity Theory Loc Inh  O coeff 0b95e5f6f887 construction uses the P2 M Positivity Theory Loc Inh  O coeff 0b95e5f6f887 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L62-L63

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__O_coeff_0b95e5f6f887 (n : ℕ) :
    PreTilt.coeff n (εO l) = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (ζO l n) := by sorry

alias «PositivityTheory».«LocInh».«εO_coeff» := P2M_PositivityTheory_LocInh__O_coeff_0b95e5f6f887
