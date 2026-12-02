-- Prove2me | Theorems.hex_fc.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sheet_term
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.sheet_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:10:18.083393+00:00
-- url     : https://prove2.me/theorems/fcd7436a-f9ec-53c6-b345-5e0a34026c15
-- title:
--   Cusp: sheet term
-- statement:
--   The Cusp construction uses the sheet term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L309-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L309-L360

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.sheet_term : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)) (n : ℕ) (Ψ : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ) (A : HermLine J) (G : ((Σ k, J k) → ℂ) → ℝ) (t : Fin n → ℂ), IsArithVar P (n + 1) → IsOpen V → DifferentiableOn ℂ γ V → (∀ t ∈ V, γ t ∈ mcPts P) → t ∈ sheetReg Ψ γ V → ContDiffAt ℝ 2 (fun t' => Real.log (A.h (γ t'))) t → (∀ w' ∈ torusSat {γ t}, G w' = G (γ t)) → sheetProj Ψ γ t ∉ badSet P Ψ → sheetDensity P Ψ (fun (_ : Fin n) z => Real.log (A.h z)) G (sheetProj Ψ γ t) (sheetNorm Ψ (γ t)) = G (γ t) * maDensity (fun (_ : Fin n) t' => Real.log (A.h (γ t'))) t / jacN (sheetProj Ψ γ) t := by sorry
