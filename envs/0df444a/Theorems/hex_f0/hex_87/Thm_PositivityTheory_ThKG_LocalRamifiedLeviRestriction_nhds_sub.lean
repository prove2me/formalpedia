-- Prove2me | Theorems.hex_f0.hex_87.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_nhds_sub
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.nhds_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:28:56.85351+00:00
-- url     : https://prove2.me/theorems/f087687c-d21f-5fd1-8a1a-3d411a1b18a0
-- title:
--   Local Ramified Levi Restriction: nhds sub
-- statement:
--   The Local Ramified Levi Restriction construction uses the nhds sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L68-L69

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.nhds_sub {x : V} {B : Set V} (hB : B ∈ 𝓝 x) : {h | x + h ∈ B} ∈ 𝓝 (0 : V) := by sorry
