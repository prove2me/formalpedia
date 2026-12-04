-- Prove2me | Theorems.hex_f9.hex_ad.Thm_PositivityTheory_ThKEnd_Cusp_LocB_scale
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:01.315114+00:00
-- url     : https://prove2.me/theorems/f9add952-6b7f-52a7-8503-0e73e5095c8a
-- title:
--   Loc B: scale
-- statement:
--   The Loc B construction uses the scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L93-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L93-L116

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.scale (h : IsUnif ϖ) (hl : LeftLaw ξ l) (a : Fin n) (i : Fin d) (p : ℤ) (β γ : Fin d → ℤ) :
    val ϖ l a i p ∅ β γ = ξ ϖ * val ϖ l a i (p + 1) (Finset.univ.erase a) (fun y => β y + 1) γ := by sorry
