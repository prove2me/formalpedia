-- Prove2me | Theorems.hex_fb.hex_16.Thm_PositivityTheory_ThKEnd_Cusp_LocB_bx_weights
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.bx_weights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:43.331981+00:00
-- url     : https://prove2.me/theorems/fb160923-8137-5693-a581-b1ffdad64116
-- title:
--   Loc B: bx weights
-- statement:
--   The Loc B construction uses the bx weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L208-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L208-L217

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
  {ξ : kˣ →* ℂˣ} {ψ : AddChar k ℂ} {c : ℤ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ} {i₀ i₁ : Fin d}

theorem PositivityTheory.ThKEnd.Cusp.LocB.bx_weights (h : IsUnif ϖ) (hl : LeftLaw ξ l) (T : Finset (Fin n)) : ∃ w : Fin n → ℂ, ∀ p μ,
    bx ϖ l i₀ i₁ T p μ - bx ϖ l i₀ i₁ ∅ p μ = ∑ a ∈ T, w a * val ϖ l a i₀ p ∅ (bs i₁ μ) (bs i₁ μ) := by sorry
