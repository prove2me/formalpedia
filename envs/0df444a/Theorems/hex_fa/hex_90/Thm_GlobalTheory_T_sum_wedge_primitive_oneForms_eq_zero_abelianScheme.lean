-- Prove2me | Theorems.hex_fa.hex_90.Thm_GlobalTheory_T_sum_wedge_primitive_oneForms_eq_zero_abelianScheme
-- name    : GlobalTheory.T.sum_wedge_primitive_oneForms_eq_zero_abelianScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:54:59.054509+00:00
-- url     : https://prove2.me/theorems/fa90c860-acb5-5604-bf06-4214eda6bb00
-- title:
--   T: sum wedge primitive one Forms eq zero abelian Scheme
-- statement:
--   The T construction uses the sum wedge primitive one Forms eq zero abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianScheme
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_b4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_wedge_primitive_oneForms_eq_zero_abelianScheme : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (n : ℕ) (u v : Fin n → GlobForm A.hom), wsum (OAff (A ⊗ A).hom) (fun k ↦ pF μ[A] (u k)) (fun k ↦ pF μ[A] (v k)) = wsum (OAff (A ⊗ A).hom) (fun k ↦ pF (fst A A) (u k)) (fun k ↦ pF (fst A A) (v k)) + wsum (OAff (A ⊗ A).hom) (fun k ↦ pF (snd A A) (u k)) (fun k ↦ pF (snd A A) (v k)) → wsum (OAff A.hom) u v = 0 := by sorry
