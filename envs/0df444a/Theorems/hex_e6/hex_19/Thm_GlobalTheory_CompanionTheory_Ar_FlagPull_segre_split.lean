-- Prove2me | Theorems.hex_e6.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_segre_split
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.segre_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:20:12.199859+00:00
-- url     : https://prove2.me/theorems/e619645b-3ce1-5c1a-8ab1-ae110ece6444
-- title:
--   Flag Pull: segre split
-- statement:
--   The Flag Pull construction uses the segre split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L191-L193

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.segre_split (c : ∀ k', J' k') (hκ : Function.Injective κ) [DecidableEq K'] :
    ∏ k', y' ⟨k', c k'⟩ = (∏ k, y' ⟨κ k, c (κ k)⟩) * ∏ k' ∈ (Finset.univ.image κ)ᶜ, y' ⟨k', c k'⟩ := by sorry
