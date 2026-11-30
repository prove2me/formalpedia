-- Prove2me | Theorems.hex_f7.hex_97.Thm_GlobalTheory_CompanionTheory_SatakeBessel_proj
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:00.296889+00:00
-- url     : https://prove2.me/theorems/f797ecb9-3a10-506c-9632-10b95de633d7
-- title:
--   Satake Bessel: proj
-- statement:
--   The Satake Bessel construction uses the proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L246-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L246-L262

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.SatakeBessel.proj (hψ : PsiOK ψ) {ρ : Representation ℂ (GL (Fin n) F) V} (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hU : ∀ x u u', B (ρ (col n 0 x) u) (ρ (col n 0 x) u') = B u u')
    (M : ℕ) (hM : MeasurableSet (lat F (0 + 1) M)) (ξ : Fin (0 + 1) → F) (v W : V)
    (hl : ∀ l : V →ₗ[ℂ] ℂ, l W = ∫ x in lat F (0 + 1) M, ψ (-(ξ ⬝ᵥ x)) * l (ρ (col n 0 x) v)
      ∂(Measure.pi fun _ => μ))
    (he : ∀ y ∈ lat F (0 + 1) M, ρ (col n 0 y) W = ψ (ξ ⬝ᵥ y) • W) :
    B W W = (((Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) M) : ℝ) : ℂ) * B W v := by sorry
