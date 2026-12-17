-- Prove2me | Theorems.hex_e5.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Approx_abelianScheme_descends_to_fg_subring
-- name    : GlobalTheory.CompanionTheory.Ar.Approx.abelianScheme_descends_to_fg_subring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:21:52.900979+00:00
-- url     : https://prove2.me/theorems/e572ca18-01c4-58a6-b9e7-b2cfab57bbab
-- title:
--   Approx: abelian Scheme descends to fg subring
-- statement:
--   The Approx construction uses the abelian Scheme descends to fg subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianSchemeSpreadsOutFiniteTypeSubring.lean#L45-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianSchemeSpreadsOutFiniteTypeSubring.lean#L45-L79

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_aa.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricallyConnectedDescendsToFinitelyGenerateStatement
import Definitions.hex_0c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SeparatedPropernessFgSubalgebraStatement
import Definitions.hex_30.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemeModelBaseChangeSubalgebraStatement
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemeSpreadsOutFiniteTypeSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Approx

theorem GlobalTheory.CompanionTheory.Ar.Approx.abelianScheme_descends_to_fg_subring : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (F : Finset R), IsAbelianScheme A → ∃ (S : Subring R) (B : Over (Sp S)) (_ : GrpObj B) (φ : A.left ⟶ B.left), (F : Set R) ⊆ S ∧ Algebra.FiniteType ℤ S ∧ IsAbelianScheme B ∧ IsGrpPullback A B (spMap S.subtype) φ := by sorry
