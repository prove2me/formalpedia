-- Prove2me | Theorems.hex_dd.hex_05.Thm_GlobalTheory_tensorProduct_algEquiv_of_isPullback_spec
-- name    : GlobalTheory.tensorProduct_algEquiv_of_isPullback_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:38:11.867523+00:00
-- url     : https://prove2.me/theorems/dd05ebf2-1645-44d3-b200-f9dbe800beb9
-- title:
--   Global Theory: tensor Product alg Equiv of is Pullback spec
-- statement:
--   The Global Theory construction uses the tensor Product alg Equiv of is Pullback spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProductAlgEquivOfIsPullbackSpec.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProductAlgEquivOfIsPullbackSpec.lean#L9-L22

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductAlgEquivOfIsPullbackSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.tensorProduct_algEquiv_of_isPullback_spec : ∀ (R S B C : Type) [CommRing R] [CommRing S] [CommRing B] [CommRing C] [Algebra R S] [Algebra R B] [Algebra S C] (a : Sp C ⟶ Sp B), IsPullback a (spMap (algebraMap S C)) (spMap (algebraMap R B)) (spMap (algebraMap R S)) → Nonempty ((S ⊗[R] B) ≃ₐ[S] C) := by sorry
