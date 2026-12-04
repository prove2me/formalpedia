-- Prove2me | Theorems.hex_e1.hex_57.Thm_PositivityTheory_ThK_SplitLoc_smooth_of_eventually
-- name    : PositivityTheory.ThK.SplitLoc.smooth_of_eventually
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:47.209521+00:00
-- url     : https://prove2.me/theorems/e1571232-572e-5c8f-9bd7-722bab04faca
-- title:
--   Split Loc: smooth of eventually
-- statement:
--   The Split Loc construction uses the smooth of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L57-L65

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

theorem PositivityTheory.ThK.SplitLoc.smooth_of_eventually {n : ℕ} {χ : kˣ →* ℂˣ} (z : ℂ)
    (h : ∀ᶠ g in 𝓝 (1 : GL (Fin n) k), (χ (GeneralLinearGroup.det g) : ℂ) * apow (GeneralLinearGroup.det g) z = 1) :
    IsSmooth (detRep (Fin n) χ) := by sorry
