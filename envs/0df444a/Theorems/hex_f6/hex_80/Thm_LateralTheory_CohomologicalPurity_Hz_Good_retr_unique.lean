-- Prove2me | Theorems.hex_f6.hex_80.Thm_LateralTheory_CohomologicalPurity_Hz_Good_retr_unique
-- name    : LateralTheory.CohomologicalPurity.Hz.Good.retr_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:31.425794+00:00
-- url     : https://prove2.me/theorems/f680bbca-bc4a-58e4-9675-53a6e8c5b6ba
-- title:
--   Good: retr unique
-- statement:
--   The Good construction uses the retr unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L23-L30

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_fa.hex_4c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStagePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.Good.retr_unique {A S : Type} [CommRing A] [CommRing S] {φ : A →+* S} {I : Ideal A} (h : Good φ I)
    (χ χ' : S →+* A ⧸ I) (hχ : χ.comp φ = Ideal.Quotient.mk I) (hχ' : χ'.comp φ = Ideal.Quotient.mk I) : χ = χ' := by sorry
