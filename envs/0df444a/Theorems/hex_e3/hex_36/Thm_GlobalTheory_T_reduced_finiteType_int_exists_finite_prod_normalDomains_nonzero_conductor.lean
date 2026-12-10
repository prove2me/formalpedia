-- Prove2me | Theorems.hex_e3.hex_36.Thm_GlobalTheory_T_reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor
-- name    : GlobalTheory.T.reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:17:04.745882+00:00
-- url     : https://prove2.me/theorems/e3366d7a-7cd0-59f3-a834-477f2a18cb78
-- title:
--   T: reduced finite Type int exists finite prod normal Domains nonzero conductor
-- statement:
--   The T construction uses the reduced finite Type int exists finite prod normal Domains nonzero conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteTypeIntFiniteIndexProdNormalDomainsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteTypeIntFiniteIndexProdNormalDomainsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteTypeIntFiniteIndexProdNormalDomains
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteTypeIntFiniteIndexProdNormalDomainsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor : ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] [IsReduced R] [Nontrivial R], ∃ (n : ℕ) (D : Fin n → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, Algebra R (D i)), (∀ i, IsDomain (D i) ∧ IsIntegrallyClosed (D i) ∧ Module.Finite R (D i)) ∧ Function.Injective (algebraMap R (∀ i, D i)) ∧ ∃ a : R, a ≠ 0 ∧ ∀ r : (∀ i, D i), ∃ y : R, algebraMap R (∀ i, D i) y = algebraMap R (∀ i, D i) a * r := by sorry
