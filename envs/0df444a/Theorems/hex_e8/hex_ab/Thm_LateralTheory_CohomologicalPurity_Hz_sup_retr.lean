-- Prove2me | Theorems.hex_e8.hex_ab.Thm_LateralTheory_CohomologicalPurity_Hz_sup_retr
-- name    : LateralTheory.CohomologicalPurity.Hz.sup_retr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:18.466367+00:00
-- url     : https://prove2.me/theorems/e8ab4063-340a-53ed-92d4-2ea73514e40f
-- title:
--   Hz: sup retr
-- statement:
--   The Hz construction uses the sup retr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L16-L30

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)

theorem LateralTheory.CohomologicalPurity.Hz.sup_retr (hr : ∃ r : S →+* A ⧸ I, r.comp (algebraMap A S) = Ideal.Quotient.mk I)
    (hr' : ∃ r : S' →+* A ⧸ I, r.comp (algebraMap A S') = Ideal.Quotient.mk I) :
    ∃ r : S ⊗[A] S' →+* A ⧸ I, r.comp (algebraMap A (S ⊗[A] S')) = Ideal.Quotient.mk I := by sorry
