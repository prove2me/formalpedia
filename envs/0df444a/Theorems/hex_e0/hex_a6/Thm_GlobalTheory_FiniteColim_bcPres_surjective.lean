-- Prove2me | Theorems.hex_e0.hex_a6.Thm_GlobalTheory_FiniteColim_bcPres_surjective
-- name    : GlobalTheory.FiniteColim.bcPres_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:07.012843+00:00
-- url     : https://prove2.me/theorems/e0a6721d-170f-5ac9-8dc5-dd658ce98a3d
-- title:
--   Finite Colim: bc Pres surjective
-- statement:
--   The Finite Colim construction uses the bc Pres surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L27-L39

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

theorem GlobalTheory.FiniteColim.bcPres_surjective {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    (hφ : Function.Surjective φ) : Function.Surjective (bcPres (S := S) φ) := by sorry
