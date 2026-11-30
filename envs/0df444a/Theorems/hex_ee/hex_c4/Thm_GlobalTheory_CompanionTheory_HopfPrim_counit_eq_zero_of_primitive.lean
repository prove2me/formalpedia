-- Prove2me | Theorems.hex_ee.hex_c4.Thm_GlobalTheory_CompanionTheory_HopfPrim_counit_eq_zero_of_primitive
-- name    : GlobalTheory.CompanionTheory.HopfPrim.counit_eq_zero_of_primitive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:23.320851+00:00
-- url     : https://prove2.me/theorems/eec41135-2c0a-476c-9cd4-ea7eace38e32
-- title:
--   Hopf Prim: counit eq zero of primitive
-- statement:
--   The Hopf Prim construction uses the counit eq zero of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L70-L80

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

theorem GlobalTheory.CompanionTheory.HopfPrim.counit_eq_zero_of_primitive [Nontrivial A] (f : A)
    (hf : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) :
    Coalgebra.counit (R := k) f = 0 := by sorry
