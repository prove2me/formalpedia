-- Prove2me | Theorems.hex_e8.hex_ec.Thm_GlobalTheory_AlmostEt_trExtDer_swap
-- name    : GlobalTheory.AlmostEt.trExtDer_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:49.15594+00:00
-- url     : https://prove2.me/theorems/e8ec79fc-0e83-5dcd-bd51-a6fb6e1c2874
-- title:
--   Almost Et: tr Ext Der swap
-- statement:
--   The Almost Et construction uses the tr Ext Der swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L92-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L92-L117

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_68.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnExtensionCubeDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
variable {B C : Subalgebra A S} {tr : S → S} {n : ℕ} {a b : Fin n → S} {e : S} {D : S → M}

theorem GlobalTheory.AlmostEt.trExtDer_swap (h : IsTrData B C tr a b e) (hD : IsDerOn B D) {x y : S} (hx : x ∈ C)
    (hy : y ∈ C) : y • trExtDer tr a b e D x =
      e • ∑ j, b j • trTwistDefect tr a b D x (y * a j) := by sorry
