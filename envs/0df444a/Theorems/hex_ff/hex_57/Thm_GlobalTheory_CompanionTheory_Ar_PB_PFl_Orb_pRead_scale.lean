-- Prove2me | Theorems.hex_ff.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_pRead_scale
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb.pRead_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:42.689862+00:00
-- url     : https://prove2.me/theorems/ff57e031-2fca-57c9-8ec6-8d52a5b6a3c1
-- title:
--   Orb: p Read scale
-- statement:
--   The Orb construction uses the p Read scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalNormComparison.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalNormComparison.lean#L32-L44

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Definitions.hex_82.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventh
import Definitions.hex_ce.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntry
import Definitions.hex_e9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb.pRead_scale (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (keep : Ψ × Fin N → Prop)
    {zb zb' : (Σ k, baseIdx ι M.blk k) → ℂ} (hv : ∀ s, valAt M.x s zb' = valAt M.x s zb)
    (h : Ψ → Matrix (Fin N) (Fin N) ℂ) {u u' : (Σ k, ι k) → ℂ} (τ : Ψ) (a b : Fin N)
    (hu : ∀ k, M.blk (τ, pStep j keep τ b) = some k → ∃ t : ℂ, t ≠ 0 ∧ ∀ m : ι k, u' ⟨k, m⟩ = t * u ⟨k, m⟩) :
    pRead M F keep zb' h u' τ a b = pRead M F keep zb h u τ a b := by sorry
