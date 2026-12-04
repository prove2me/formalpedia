-- Prove2me | Theorems.hex_e6.hex_fb.Thm_PositivityTheory_ThK_SplitLoc_smooth_of_ne_zero
-- name    : PositivityTheory.ThK.SplitLoc.smooth_of_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:11.846664+00:00
-- url     : https://prove2.me/theorems/e6fb23bf-c538-5955-bffb-c346b7a49489
-- title:
--   Split Loc: smooth of ne zero
-- statement:
--   The Split Loc construction uses the smooth of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L67-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L67-L78

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}

theorem PositivityTheory.ThK.SplitLoc.smooth_of_ne_zero {α β : kˣ →* ℂˣ} {F : GL (Fin (a + a')) k → ℂ} (hF : F ∈ indSp a a' α β)
    {h : GL (Fin (a + a')) k} (h0 : F h ≠ 0) : IsSmooth (detRep (Fin a) α) ∧ IsSmooth (detRep (Fin a') β) := by sorry
