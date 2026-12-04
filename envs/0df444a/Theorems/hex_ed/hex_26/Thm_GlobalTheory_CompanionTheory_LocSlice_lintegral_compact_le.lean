-- Prove2me | Theorems.hex_ed.hex_26.Thm_GlobalTheory_CompanionTheory_LocSlice_lintegral_compact_le
-- name    : GlobalTheory.CompanionTheory.LocSlice.lintegral_compact_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:47.72748+00:00
-- url     : https://prove2.me/theorems/ed26f966-c24a-51c8-b4d2-d530a5e0281a
-- title:
--   Loc Slice: lintegral compact le
-- statement:
--   The Loc Slice construction uses the lintegral compact le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L14-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L14-L70

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice

theorem GlobalTheory.CompanionTheory.LocSlice.lintegral_compact_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (Fd P : Set G) (hF : IsFundamentalDomain Γ Fd μ) (hP : IsCompact P) (f : G → ℂ) (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (w : G → ℝ) (W : ℝ) (K : ℕ) (hw1 : ∀ x, 1 ≤ w x)
    (hw : ∀ γ ∈ Γ, ∀ p ∈ P, w (γ * p) ≤ W) (N : ℕ)
    (hN : ∀ x, {γ : Γ | (γ : G) * x ∈ P}.encard ≤ N) :
    ∫⁻ x in P, ‖f x‖ₑ ^ 2 ∂μ ≤
      N * (ENNReal.ofReal (W ^ (2 * K)) *
        ∫⁻ x in Fd, ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2 ∂μ) := by sorry
