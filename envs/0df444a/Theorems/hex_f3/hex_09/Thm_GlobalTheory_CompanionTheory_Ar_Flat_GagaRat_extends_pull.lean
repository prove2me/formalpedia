-- Prove2me | Theorems.hex_f3.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_extends_pull
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.extends_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:06:11.195802+00:00
-- url     : https://prove2.me/theorems/f309212b-2461-4a25-bf72-e61aa25a7839
-- title:
--   Gaga Rat: extends pull
-- statement:
--   The Gaga Rat construction uses the extends pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GagaLineGeneratorEmbedding.lean#L543-L571
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GagaLineGeneratorEmbedding.lean#L543-L571

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.extends_pull {K : Type} [Field K] {σ : K →+* ℂ} {s : X ⟶ Sp K} {s' : X' ⟶ Sp ℂ} {ξ : Sp Ω ⟶ X}
    {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'} (hc : f ≫ s = s' ≫ spMap σ) (hD : Dominates ξ' ξ f i)
    (hξ' : IsCptGen ξ') {L : Lat ξ Ω} (hVB : L.IsVB 1 ⊤) {W : X.Opens} {F : (Sp ℂ ⟶ X) → ℂ}
    (hW1 : ∀ p : Cpt ξ, p.1 ∈ W → L.IsGenAt p 1) {t : Ω} (x' : Sp ℂ ⟶ X') (h : genPt ξ ⤳ centre (x' ≫ f))
    (ht : L.IsGenAt ⟨centre (x' ≫ f), h⟩ t) (hE : ExtendsUnitAt s σ ξ W F t (x' ≫ f)) :
    ExtendsUnitAt s' (RingHom.id ℂ) ξ' (f ⁻¹ᵁ W) (fun y => F (y ≫ f)) (i t) x' := by sorry
