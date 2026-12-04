-- Prove2me | Theorems.hex_dd.hex_35.Thm_PositivityTheory_ThKEnd_Cusp_near
-- name    : PositivityTheory.ThKEnd.Cusp.near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:00.317236+00:00
-- url     : https://prove2.me/theorems/dd354bc8-1315-5240-80f4-d7bf1a887c2e
-- title:
--   Cusp: near
-- statement:
--   The Cusp construction uses the near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L98-L105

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

theorem PositivityTheory.ThKEnd.Cusp.near {Λ : AddSubgroup V} (hc : IsCompact (Λ : Set V)) {Y₀ : V} {Ω : Set V} (hΩ : Ω ∈ 𝓝 Y₀) :
    ∀ᶠ z : k × V in 𝓝 (0, Y₀), z.1 ≠ 0 → ∀ v ∈ scl z.1 Λ, z.2 + v ∈ Ω := by sorry
