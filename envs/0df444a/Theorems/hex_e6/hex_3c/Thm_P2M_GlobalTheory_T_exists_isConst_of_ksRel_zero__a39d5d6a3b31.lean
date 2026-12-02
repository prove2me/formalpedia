-- Prove2me | Theorems.hex_e6.hex_3c.Thm_P2M_GlobalTheory_T_exists_isConst_of_ksRel_zero__a39d5d6a3b31
-- name    : P2M_GlobalTheory_T_exists_isConst_of_ksRel_zero__a39d5d6a3b31
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:01.061455+00:00
-- url     : https://prove2.me/theorems/e63cd851-e67d-4db5-a550-7b9c466ccfb6
-- title:
--   P2 M Global Theory T exists is Const of ks Rel zero  a39d5d6a3b31: P2 M Global Theory T exists is Const of ks Rel zero  a39d5d6a3b31
-- statement:
--   The P2 M Global Theory T exists is Const of ks Rel zero  a39d5d6a3b31 construction uses the P2 M Global Theory T exists is Const of ks Rel zero  a39d5d6a3b31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsConstOfKsRelZeroStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsConstOfKsRelZeroStatement.lean#L13-L14

import Mathlib
import Definitions.hex_f0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsConstOfKsRelZero
import Definitions.hex_89.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSymm
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsConstOfKsRelZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_isConst_of_ksRel_zero__a39d5d6a3b31 : Out.Laws → ∀ (P₀ : Out.PolAV (Sp ℂ)) (u : HolUnif P₀.A P₀.L P₀.g) (Hm : Matrix (Fin P₀.g) (Fin P₀.g) ℂ) (χ : u.Λ → ℂ), GoodU u Hm χ → ∀ (R : Type) [CommRing R] (xD : R →+* DualNumber ℂ) (A : Over (Sp R)) [GrpObj A] (A' : Over (Sp (DualNumber ℂ))) [GrpObj A'] (φ : A'.left ⟶ A.left) (j : P₀.A.left ⟶ A'.left) (s : (Fin P₀.g → ℂ) → ∀ W : A.left.Opens, Γ(A.left, W) → ℂ), IsAbelianScheme A → IsAbelianScheme A' → IsGrpPullback A' A (spMap xD) φ → IsGrpPullback P₀.A A' (spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) j → KSRel u A.hom (j ≫ φ) (fun r => (xD r).snd) 0 s → ∃ ρ, IsConst A' P₀.A ρ j := by sorry

alias «GlobalTheory».«T».«exists_isConst_of_ksRel_zero'» := P2M_GlobalTheory_T_exists_isConst_of_ksRel_zero__a39d5d6a3b31
