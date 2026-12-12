-- Prove2me | Theorems.hex_f9.hex_91.Thm_GlobalTheory_AV_AbVar_isFinite_of_surjective_of_dim_eq
-- name    : GlobalTheory.AV.AbVar.isFinite_of_surjective_of_dim_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:54.021154+00:00
-- url     : https://prove2.me/theorems/f9913dd1-db74-57e1-8678-3832f3ff4750
-- title:
--   Ab Var: is Finite of surjective of dim eq
-- statement:
--   The Ab Var construction uses the is Finite of surjective of dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfSurjectiveOfDimEq.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfSurjectiveOfDimEq.lean#L12-L15

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocallyQuasiFiniteOfQuasiFiniteAt
import Definitions.hex_10.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.isFinite_of_surjective_of_dim_eq : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), A.dim = B.dim → Surjective f.hom.left → IsFinite f.hom.left := by sorry
