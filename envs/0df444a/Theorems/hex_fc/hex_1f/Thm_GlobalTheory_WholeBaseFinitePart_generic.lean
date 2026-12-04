-- Prove2me | Theorems.hex_fc.hex_1f.Thm_GlobalTheory_WholeBaseFinitePart_generic
-- name    : GlobalTheory.WholeBaseFinitePart.generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:38:02.511137+00:00
-- url     : https://prove2.me/theorems/fc1f37ab-abda-5d7d-b003-e0f962bb37d3
-- title:
--   Whole Base Finite Part: generic
-- statement:
--   The Whole Base Finite Part construction uses the generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorsionToG.lean#L62-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorsionToG.lean#L62-L111

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionToG
import Definitions.hex_a4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartImageGeneric
import Definitions.hex_d7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOfIsPullF
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralClosureFiniteLocalOfIsAdicComplete
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_c3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionToG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.WholeBaseFinitePart
open GlobalTheory.TorusModel GlobalTheory.TorsionFormCompare GlobalTheory.KernelNoTorsion
open GlobalTheory.FinitePartGeneric ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ConstLin GlobalTheory.FormalPoint

theorem GlobalTheory.WholeBaseFinitePart.generic (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R]
    [IsDomain R] [IsLocalRing R] [CharZero R] (hR : AdmBase R (maximalIdeal R)) (t : SAB H (Sp R))
    (P : PELUnif (maximalIdeal R) t) (k : ℕ) (hk : 1 ≤ k) (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N)
    (x₀ : N ⟶ t.G) (hfin : IsFinite N.hom) (htors : x₀ ^ k = 1) (hform : FormalEq P.U.toUnifPre x₀ g₀)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ N.left) (hx : OverGen F N x)
    (q : QkPt P.D.toPre F k) (hq : q.y = 0) (hg : GtPt.IsPullF F x g₀ q.g) : IsImage P F k q (x ≫ x₀.left) := by sorry
