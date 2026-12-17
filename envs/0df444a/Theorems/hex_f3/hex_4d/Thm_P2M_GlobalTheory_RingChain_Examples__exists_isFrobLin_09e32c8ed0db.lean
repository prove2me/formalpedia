-- Prove2me | Theorems.hex_f3.hex_4d.Thm_P2M_GlobalTheory_RingChain_Examples__exists_isFrobLin_09e32c8ed0db
-- name    : P2M_GlobalTheory_RingChain_Examples__exists_isFrobLin_09e32c8ed0db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:50.300815+00:00
-- url     : https://prove2.me/theorems/f34d63fb-cd94-5f24-8463-33a83ff8a783
-- title:
--   P2 M Global Theory Ring Chain Examples  exists is Frob Lin 09e32c8ed0db: P2 M Global Theory Ring Chain Examples  exists is Frob Lin 09e32c8ed0db
-- statement:
--   The P2 M Global Theory Ring Chain Examples  exists is Frob Lin 09e32c8ed0db construction uses the P2 M Global Theory Ring Chain Examples  exists is Frob Lin 09e32c8ed0db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L108-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L108-L169

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open GlobalTheory.RingChain.Examples₂
variable {A : Type} [CommRing A]

theorem P2M_GlobalTheory_RingChain_Examples__exists_isFrobLin_09e32c8ed0db (p q : ℕ) {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (a d : A)
    (hd : Associated (a ^ q) d) (eM : M ≃ₗ[A] A ⧸ Ideal.span {a}) (eN : (A ⧸ Ideal.span {d}) ≃ₗ[A] N) (hp : d ∣ (p : A)) :
    ∃ ψ : M →+ N, IsFrobLin A p q ψ := by sorry

alias «GlobalTheory».«RingChain».«Examples₂».«exists_isFrobLin» := P2M_GlobalTheory_RingChain_Examples__exists_isFrobLin_09e32c8ed0db
