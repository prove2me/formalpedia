-- Prove2me | Theorems.hex_ed.hex_6c.Thm_GlobalTheory_CompanionTheory_HopfPrim_comul_pow_of_primitive
-- name    : GlobalTheory.CompanionTheory.HopfPrim.comul_pow_of_primitive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:35.889588+00:00
-- url     : https://prove2.me/theorems/ed6c7091-a784-4087-bcde-0d04fb33c3e3
-- title:
--   Hopf Prim: comul pow of primitive
-- statement:
--   The Hopf Prim construction uses the comul pow of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L8-L18

import Mathlib
import Definitions.hex_47.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfPrim
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A]

theorem GlobalTheory.CompanionTheory.HopfPrim.comul_pow_of_primitive (f : A)
    (hf : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) (i : ℕ) :
    Coalgebra.comul (R := k) (f ^ i) =
      ∑ l ∈ Finset.range (i + 1), (i.choose l : k) • ((f ^ l) ⊗ₜ[k] (f ^ (i - l))) := by sorry
