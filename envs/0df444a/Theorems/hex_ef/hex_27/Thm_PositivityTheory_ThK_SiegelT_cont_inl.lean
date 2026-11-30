-- Prove2me | Theorems.hex_ef.hex_27.Thm_PositivityTheory_ThK_SiegelT_cont_inl
-- name    : PositivityTheory.ThK.SiegelT.cont_inl
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:11:21.902313+00:00
-- url     : https://prove2.me/theorems/ef27695c-0a99-4d01-a8bc-15a18540331a
-- title:
--   Siegel T: cont inl
-- statement:
--   The Siegel T construction uses the cont inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SiegelTransportAn.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SiegelTransportAn.lean#L43-L43

import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_6d.hex_4e.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransportAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SiegelT
open Matrix GlobalTheory.WeilM Topology Filter
variable {R : Type} [TopologicalSpace R] [T2Space R] {κ κ' : Type}
omit [T2Space R]

theorem PositivityTheory.ThK.SiegelT.cont_inl : Continuous fun z : κ ⊕ κ' → R => z ∘ Sum.inl := by sorry
