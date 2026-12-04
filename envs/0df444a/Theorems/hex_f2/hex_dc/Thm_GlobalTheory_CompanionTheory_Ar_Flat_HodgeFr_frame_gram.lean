-- Prove2me | Theorems.hex_f2.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_frame_gram
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.frame_gram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:17:31.312645+00:00
-- url     : https://prove2.me/theorems/f2dc62ba-afe5-5a60-93d2-96e951b8f664
-- title:
--   Hodge Fr: frame gram
-- statement:
--   The Hodge Fr construction uses the frame gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L306-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L306-L365

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Definitions.hex_6d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFormOfIsHodgeGram
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_04.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogenyStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.frame_gram {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
    {Z : CptOver Y U} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
    {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y S y} {i : Z.Ω →+* Ω} {j : Z.V →+ 𝔐.Li} (ht : CptIn.IsTie Z 𝔐 i j)
    {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} (hc : genPt 𝔐.ξ ⤳ centre z) {y₀ : Sp ℂ ⟶ Xo.XF c}
    (hz : z ≫ 𝔐.f = y₀ ≫ Y.j) (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ 𝔐.f (centre z)) {L : Lat (Z.ξ₀ ≫ Y.j) Z.V} {V : Lat 𝔐.ξ 𝔐.Li} {n : ℕ}
    {b : Fin n → Z.V} (hb : L.IsFrameAt b ⟨𝔐.f (centre z), h⟩)
    (hV : V ⟨centre z, hc⟩ = L.pull 𝔐.ξ 𝔐.f j ⟨centre z, hc⟩) {v : Vecs y₀ n} (hv : Rep.IsValFam Z y₀ b v)
    (htan : ∀ k, IsTanAt Xo.univ.t.G (under y₀) (v k)) {bp : Fin n → 𝔐.Li} (hbp : V.IsFrameAt bp ⟨centre z, hc⟩)
    {Γ : Matrix (Fin n) (Fin n) ℂ} (hΓ : 𝔐.M.GramAt 𝔐.t.PP.L z bp Γ) :
    ∃ (d : Ω) (r : ℂ) (Γ₀ : Matrix (Fin n) (Fin n) ℂ), r ≠ 0 ∧ ValAt 𝔐.ξ z d r ∧
      exteriorPower.ιMulti Ω n (fun k => j (b k)) = d • exteriorPower.ιMulti Ω n bp ∧
      IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y₀) v Γ₀ ∧ ‖Γ₀.det‖ = ‖r‖ ^ 2 * ‖Γ.det‖ := by sorry
