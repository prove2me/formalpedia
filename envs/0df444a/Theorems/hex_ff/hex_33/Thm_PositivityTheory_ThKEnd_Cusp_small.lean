-- Prove2me | Theorems.hex_ff.hex_33.Thm_PositivityTheory_ThKEnd_Cusp_small
-- name    : PositivityTheory.ThKEnd.Cusp.small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:45:43.564715+00:00
-- url     : https://prove2.me/theorems/ff33e03d-51d3-5ab5-8343-f9f311ad34a5
-- title:
--   Cusp: small
-- statement:
--   The Cusp construction uses the small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L109-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L109-L132

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]

theorem PositivityTheory.ThKEnd.Cusp.small {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {φ : V → ℂ}
    (hφ : φ ∈ SB V) (h : ∀ Y₀, φ Y₀ ≠ 0 → ∃ Ω ∈ 𝓝 Y₀, ∀ a : k, a ≠ 0 → ∀ x, (∀ v ∈ scl a Λ, x + v ∈ Ω) → l (cosI (scl a Λ) x) = 0) :
    l φ = 0 := by sorry
