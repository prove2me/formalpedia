-- Prove2me | Theorems.hex_e9.hex_bf.Thm_GlobalTheory_CompanionTheory_TwUnfold_lintegral_fd_le
-- name    : GlobalTheory.CompanionTheory.TwUnfold.lintegral_fd_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:26:57.255142+00:00
-- url     : https://prove2.me/theorems/e9bf0c80-ebd2-508a-9dd6-d2a5bc6f0ccf
-- title:
--   Tw Unfold: lintegral fd le
-- statement:
--   The Tw Unfold construction uses the lintegral fd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L12-L29

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold

theorem GlobalTheory.CompanionTheory.TwUnfold.lintegral_fd_le {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] {Fd K : Set G} (hFd : IsFundamentalDomain Γ Fd μ) (hK : MeasurableSet K)
    (Ψ : G → ℝ≥0∞) (hinv : ∀ γ ∈ Γ, ∀ x, Ψ (γ * x) = Ψ x) (hsupp : ∀ x, Ψ x ≠ 0 → ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * k) :
    ∫⁻ x in Fd, Ψ x ∂μ ≤ ∫⁻ x in K, Ψ x ∂μ := by sorry
