-- Prove2me | Theorems.hex_e9.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_cuspData_of_family
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.cuspData_of_family
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:25:27.12103+00:00
-- url     : https://prove2.me/theorems/e9b9b00f-1fa8-5634-be6d-864b74d80c51
-- title:
--   Lin: cusp Data of family
-- statement:
--   The Lin construction uses the cusp Data of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L303-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L303-L364

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.cuspData_of_family : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (V : Ψ → Type) [∀ τ, AddCommGroup (V τ)] [∀ τ, Module Ω (V τ)] (Dc : ComponentData II Ψ K J Ω V) (T : Set ((Σ k, J k) → ℂ)) (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F₀ : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (emb : Ψ → (𝓞 E →+* ℂ)) (R : ((Σ k, J k) → ℂ) → RiemLat E g Λ), T.Nonempty → Function.Injective emb → (∀ w ∈ T, (R w).form = F₀) → (∀ w ∈ T, ∀ τ, Module.finrank ℂ (eigSp (R w).B (emb τ)) = Dc.N - Dc.j) → (∀ w ∈ T, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → torusSmul c w ∈ T ∧ R (torusSmul c w) = R w) → ∃ C : CuspDataOn Dc T (𝓞 E) Λ, C.emb = emb ∧ ∀ w ∈ T, Origin.IsPeriodAt C w (R w).P (R w).Hm (fun a => LinearMap.toMatrix' ((R w).B a)) := by sorry
