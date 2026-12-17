-- Prove2me | Theorems.hex_f5.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StrictStarFunction_exists_starFun_strict
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StrictStarFunction.exists_starFun_strict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:20.267964+00:00
-- url     : https://prove2.me/theorems/f5215c45-1406-5ba4-85b1-dd077ec5d790
-- title:
--   Strict Star Function: exists star Fun strict
-- statement:
--   The Strict Star Function construction uses the exists star Fun strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StrictStarFunctionBounds.lean#L16-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StrictStarFunctionBounds.lean#L16-L135

import Mathlib
import Definitions.hex_fc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionFunctionIntegralStrictlyCon
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_de.hex_c1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthBoundedDenominatorStatement
import Definitions.hex_c0.hex_c1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_UniformCellBoundPolyhedralFanStatement
import Definitions.hex_de.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthGapOnCellStatement
import Definitions.hex_0c.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CentreFunctionOneOnCellStatement
import Definitions.hex_c5.hex_4d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedFormDecompositionBoundStatement
import Definitions.hex_00.hex_01.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionOffCellStatement
import Definitions.hex_c3.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StrictStarFunctionBounds
import Theorems.hex_14.hex_fa.Thm_GlobalTheory_PolFan_StarKey_exists_starFun_strict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StrictStarFunction

theorem GlobalTheory.CompanionTheory.Ar.Fan.StrictStarFunction.exists_starFun_strict : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ w : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsCentreSet bar q ψ w → ∃ K D : ℕ, 0 < K ∧ 0 < D ∧ (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, (starFun bar ψ w K D).evalZ β = n) ∧ (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → (∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone γ β → w.evalZ β = 0) → IsStrict bar (starFun bar ψ w K D) γ) ∧ (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → ∀ β₀ ∈ balForms bar X, (∀ y, 0 ≤ β₀ y y) → w.evalZ β₀ = 1 → InRCone γ β₀ → ∀ (m' : ℕ) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsFaceCut γ s h → 0 < h β₀ → IsStrict bar (starFun bar ψ w K D) (Fin.cons β₀ fun j => γ (s j))) := by sorry
