-- Prove2me | Theorems.hex_de.hex_d3.Thm_GlobalTheory_T_card_isGaloisTwistedNormGL_mul_card_GL
-- name    : GlobalTheory.T.card_isGaloisTwistedNormGL_mul_card_GL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:43:32.041074+00:00
-- url     : https://prove2.me/theorems/ded3d291-5bde-5b27-ae29-378a3cf7127b
-- title:
--   T: card is Galois Twisted Norm GL mul card GL
-- statement:
--   The T construction uses the card is Galois Twisted Norm GL mul card GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIsGaloisTwistedNormGLMulCardGLStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIsGaloisTwistedNormGLMulCardGLStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGL
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_isGaloisTwistedNormGL_mul_card_GL : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (γ : GL (Fin n) F), Nat.card {δ : GL (Fin n) F' // IsNorm s δ γ} * Nat.card (GL (Fin n) F) = Nat.card {γ' : GL (Fin n) F // IsConj γ γ'} * Nat.card (GL (Fin n) F') := by sorry
