-- Prove2me | Theorems.hex_ea.hex_2a.Thm_GlobalTheory_PDiv_convPow_prime_apply
-- name    : GlobalTheory.PDiv.convPow_prime_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:42.777698+00:00
-- url     : https://prove2.me/theorems/ea2ac1a7-eb1e-5b82-ae9a-2b847dadb4b9
-- title:
--   PDiv: conv Pow prime apply
-- statement:
--   The PDiv construction uses the conv Pow prime apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L43-L57

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R A : Type} [CommRing R] [CommRing A]
variable [Bialgebra R A]
variable [IsCocomm R A]

theorem GlobalTheory.PDiv.convPow_prime_apply (h : (p : R) = 0) {B ι : Type} [CommRing B] [Algebra R B] (s : Finset ι)
    (φ : ι → CartierDual R A) (b : ι → B) (f : A →ₗ[R] B) (hf : ∀ a, f a = ∑ i ∈ s, φ i a • b i)
    (a : A) : (toConv f ^ p) a = ∑ i ∈ s, (φ i ^ p) a • b i ^ p := by sorry
