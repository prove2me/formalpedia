-- Prove2me | Theorems.hex_e2.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_scaledCusp_Nz
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Fake.scaledCusp_Nz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:49.984143+00:00
-- url     : https://prove2.me/theorems/e2a4b8f6-0e73-5d8c-aa07-e927b10994fd
-- title:
--   Fake: scaled Cusp Nz
-- statement:
--   The Fake construction uses the scaled Cusp Nz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsCuspDataForTorusInvariant.lean#L188-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsCuspDataForTorusInvariant.lean#L188-L229

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Fake
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Fake.scaledCusp_Nz [Nonempty Ψ] (D : ComponentData II Ψ K J Ω E) {I : Submodule ℤ (Fin 2 → ℤ)} (hI0 : I ≠ ⊥)
    (hI : IsIsoSub sympForm I) : ∃ c : ℝ, 1 ≤ c ∧ ∀ l hl z,
      (scaledCusp D l hl).Nz z I = Real.exp (l z) ^ (2 * Fintype.card Ψ) * c := by sorry
