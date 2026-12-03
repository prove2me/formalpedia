-- Prove2me | Theorems.hex_f0.hex_d8.Thm_GlobalTheory_NormHom_push_comp
-- name    : GlobalTheory.NormHom.push_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:02:03.346319+00:00
-- url     : https://prove2.me/theorems/f0d89508-5197-50dc-86f7-86301f9855ce
-- title:
--   Norm Hom: push comp
-- statement:
--   The Norm Hom construction uses the push comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieAlgebraSquaredLengthCompPairingHom.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieAlgebraSquaredLengthCompPairingHom.lean#L28-L33

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_bb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairingStatement
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplexStatement
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCubeLBPairingIsoBaseChangeStatement
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairingsStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.NormHom
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A C : Over S} {A' C' : Over S'}
  [GrpObj A] [GrpObj C] [GrpObj A'] [GrpObj C'] {φ : A'.left ⟶ A.left} {ψ : C'.left ⟶ C.left}

theorem GlobalTheory.NormHom.push_comp (h : IsGrpPullback A' A f φ) (h' : IsGrpPullback C' C f ψ) {p : A ⟶ C} {p' : A' ⟶ C'}
    (e : p'.left ≫ ψ = φ ≫ p.left) {T : Over S'} (x : T ⟶ A') :
    pushHom h' T (x ≫ p') = pushHom h T x ≫ p := by sorry
