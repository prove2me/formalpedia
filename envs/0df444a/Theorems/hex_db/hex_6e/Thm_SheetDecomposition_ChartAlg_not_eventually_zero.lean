-- Prove2me | Theorems.hex_db.hex_6e.Thm_SheetDecomposition_ChartAlg_not_eventually_zero
-- name    : SheetDecomposition.ChartAlg.not_eventually_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:38.569373+00:00
-- url     : https://prove2.me/theorems/db6e3a80-9616-4569-9f12-6c3580c3279f
-- title:
--   Chart Alg: not eventually zero
-- statement:
--   The Chart Alg construction uses the not eventually zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsAlg.lean#L82-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsAlg.lean#L82-L139

import Mathlib
import Definitions.hex_a8.hex_f5.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartAlg
open MvPolynomial Filter Topology

theorem SheetDecomposition.ChartAlg.not_eventually_zero {σ : Type} [Fintype σ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Ideal (MvPolynomial σ ℤ)) [P.IsPrime]
    (hP : Algebra.trdeg ℤ (MvPolynomial σ ℤ ⧸ P) ≤ (Module.finrank ℂ E : Cardinal))
    (Γ : E → σ → ℂ) (w₀ : E) (L : E →L[ℂ] (σ → ℂ)) (hΓ : HasStrictFDerivAt Γ L w₀) (hL : Function.Injective L)
    (hv : ∀ f ∈ P, ∀ᶠ w in 𝓝 w₀, aeval (Γ w) f = 0) (g : MvPolynomial σ ℤ) (hg : g ∉ P) :
    ¬ ∀ᶠ w in 𝓝 w₀, aeval (Γ w) g = 0 := by sorry
