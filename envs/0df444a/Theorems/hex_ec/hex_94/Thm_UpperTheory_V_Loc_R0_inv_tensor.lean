-- Prove2me | Theorems.hex_ec.hex_94.Thm_UpperTheory_V_Loc_R0_inv_tensor
-- name    : UpperTheory.V.Loc.R0.inv_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:36.085544+00:00
-- url     : https://prove2.me/theorems/ec949f8a-435b-4e45-b10c-abbb17413c8a
-- title:
--   R0: inv tensor
-- statement:
--   The R0 construction uses the inv tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L10-L37

import Mathlib
import Definitions.hex_8b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BasisOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {Q E F B H : Type} [Field Q] [Field E] [Algebra Q E] [Field F] [Algebra Q F]
  [CommRing B] [Algebra Q B] [Algebra F B] [IsScalarTower Q F B]

theorem UpperTheory.V.Loc.R0.inv_tensor [FiniteDimensional Q E] (a : H → B ≃ₐ[Q] B)
    (ha : ∀ b, (∀ g, a g b = b) → ∃ c : F, algebraMap F B c = b) (z : E ⊗[Q] B)
    (hz : ∀ g, (a g).toLinearMap.lTensor E z = z) :
    ∃ c : E ⊗[Q] F, (IsScalarTower.toAlgHom Q F B).toLinearMap.lTensor E c = z := by sorry
