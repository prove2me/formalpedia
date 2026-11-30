-- Prove2me | Theorems.hex_fa.hex_13.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_core
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:21.916875+00:00
-- url     : https://prove2.me/theorems/fa1338f0-e58d-44ea-878b-cd7ac73c475b
-- title:
--   TZ: core
-- statement:
--   The TZ construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L289-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L289-L344

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.core (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (SV : ∀ (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ cz v ⬝ᵥ (G *ᵥ cz v) ≤ T n / δ) :
    ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → Cov G (C / δ) := by sorry
