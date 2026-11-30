-- Prove2me | Theorems.hex_e6.hex_37.Thm_UpperTheory_V_Loc_Thick_rTensor_sm
-- name    : UpperTheory.V.Loc.Thick.rTensor_sm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:40.783054+00:00
-- url     : https://prove2.me/theorems/e63731ee-5c51-406e-9083-bb3a3ed3a2f2
-- title:
--   Thick: r Tensor sm
-- statement:
--   The Thick construction uses the r Tensor sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L323-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L323-L332

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
variable {A' V' : Type} [CommRing A'] [Algebra Q A'] [AddCommGroup V'] [Module A' V'] [Module Q V']
  [IsScalarTower Q A' V']

theorem UpperTheory.V.Loc.Thick.rTensor_sm (q : A →ₗ[Q] A') (p : V →ₗ[Q] V') (hp : ∀ a v, p (a • v) = q a • p v) (c : A ⊗[Q] F)
    (y : V ⊗[Q] P) : p.rTensor P (sm V P c y) = sm V' P (q.rTensor F c) (p.rTensor P y) := by sorry
