-- Prove2me | Theorems.hex_e5.hex_80.Thm_GlobalTheory_GraphClosure_exists_normalised_graph_closure
-- name    : GlobalTheory.GraphClosure.exists_normalised_graph_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:20:38.014657+00:00
-- url     : https://prove2.me/theorems/e580ac06-de4e-5cf0-b032-2cf9d623fdf7
-- title:
--   Graph Closure: exists normalised graph closure
-- statement:
--   The Graph Closure construction uses the exists normalised graph closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalisedGraphClosure.lean#L30-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalisedGraphClosure.lean#L30-L81

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GraphClosure

theorem GlobalTheory.GraphClosure.exists_normalised_graph_closure : ∀ (O O₂ : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [CommRing O₂] (b : O₂ →+* O) (X₁ X₂ : Scheme.{0}) (s₁ : X₁ ⟶ Sp O) (s₂ : X₂ ⟶ Sp O₂) (U : X₁.Opens) (g : U.toScheme ⟶ X₂), IsProjOver s₁ → IsProjOver s₂ → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X₁ → Flat s₁ → g ≫ s₂ = U.ι ≫ s₁ ≫ spMap b → ∃ (X' : Scheme.{0}) (f₁ : X' ⟶ X₁) (f₂ : X' ⟶ X₂) (j : U.toScheme ⟶ X'), IsProjOver (f₁ ≫ s₁) ∧ ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X' ∧ Flat (f₁ ≫ s₁) ∧ IsPullback j (𝟙 U.toScheme) f₁ U.ι ∧ Dense (Set.range j) ∧ j ≫ f₂ = g ∧ IsFinite (prod.lift f₁ f₂) := by sorry
