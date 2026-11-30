-- Prove2me | Theorems.hex_db.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Centre_exists_centre
-- name    : GlobalTheory.CompanionTheory.Ar.Centre.exists_centre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:45:51.778291+00:00
-- url     : https://prove2.me/theorems/dba80aac-cb15-46f7-8189-f12a1b81c6f4
-- title:
--   Centre: exists centre
-- statement:
--   The Centre construction uses the exists centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CentreSetDominatingPoint.lean#L27-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CentreSetDominatingPoint.lean#L27-L87

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_38.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLeIffSpecializesStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_6e.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CentreSetDominatingPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Centre

theorem GlobalTheory.CompanionTheory.Ar.Centre.exists_centre : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω') (p' : Cpt ξ'), p' ∈ ctrSet o x i ξ' → ∃ p₀ : Cpt M.ξ, ((∀ a ∈ regAt M.ξ p₀, i a ∈ regAt ξ' p') ∧ ∀ a ∈ regAt M.ξ p₀, unitAt ξ' p' (i a) → unitAt M.ξ p₀ a) ∧ (∀ p : Cpt M.ξ, (∀ a ∈ regAt M.ξ p, i a ∈ regAt ξ' p') → p₀.1 ⤳ p.1) ∧ ∀ c, x c ≠ 0 → (∀ j, i (x j / x c) ∈ regAt ξ' p') → InChart M.ξ x c p₀ := by sorry
