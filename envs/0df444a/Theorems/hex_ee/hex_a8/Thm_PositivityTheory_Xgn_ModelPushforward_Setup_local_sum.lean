-- Prove2me | Theorems.hex_ee.hex_a8.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_local_sum
-- name    : PositivityTheory.Xgn.ModelPushforward.Setup.local_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:49.789237+00:00
-- url     : https://prove2.me/theorems/eea85133-2f4d-5fee-87d5-0dce01527b98
-- title:
--   Setup: local sum
-- statement:
--   The Setup construction uses the local sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ModelPushforwardFibreDegree.lean#L808-L879
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ModelPushforwardFibreDegree.lean#L808-L879

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
variable {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
variable {r : MRing ι₀ R →+* MRing ι R}
omit [∀ k, Fintype (ι₀ k)]

theorem PositivityTheory.Xgn.ModelPushforward.Setup.local_sum (S : Setup φ P 𝒲) [Fintype 𝒲] (hr : Proj r) {W : Ideal (MRing ι₀ R)}
    (hW : IsMultiProjPrime W) (hPW : P.comap r ≤ W) (hfib : ∀ W' ∈ 𝒲, W'.comap r ∈ ({W} : Set _))
    (hy : ∀ y, IsMultiProjPrime y → P ≤ y → y.comap r ≤ W → y = P ∨ y ∈ 𝒲)
    (hanti : ∀ W₁ ∈ 𝒲, ∀ W₂ ∈ 𝒲, W₁ ≤ W₂ → W₁ = W₂)
    [IsLocalRing (loc (φ.comp r) {W})] [IsNoetherianRing (loc (φ.comp r) {W})]
    (hdim : ringKrullDim (loc (φ.comp r) {W}) = 1)
    (E : 𝒲 → Type) [∀ W', Field (E W')] (ψ : ∀ W', MRing ι R →+* E W')
    (hψ : ∀ (W' : 𝒲) F, ψ W' F = 0 ↔ F ∈ W'.1) (α : L) (hα : α ∈ loc (φ.comp r) {W}) (h0 : α ≠ 0)
    (hα' : ∀ W' : 𝒲, α ∈ loc φ {W'.1}) :
    ∑ W' : 𝒲, Ring.ord (loc φ {W'.1}) ⟨α, hα' W'⟩ *
        (((ffield ((ψ W').comp r)).relfinrank (ffield (ψ W')) : ℕ) : ℕ∞) =
      (((ffield (φ.comp r)).relfinrank (ffield φ) : ℕ) : ℕ∞) *
        Ring.ord (loc (φ.comp r) {W}) ⟨α, hα⟩ := by sorry
