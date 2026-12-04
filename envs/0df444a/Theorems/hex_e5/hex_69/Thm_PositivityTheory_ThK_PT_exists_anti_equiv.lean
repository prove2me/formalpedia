-- Prove2me | Theorems.hex_e5.hex_69.Thm_PositivityTheory_ThK_PT_exists_anti_equiv
-- name    : PositivityTheory.ThK.PT.exists_anti_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:44.45751+00:00
-- url     : https://prove2.me/theorems/e5690bd3-fe97-5f64-b178-b97b7b987a12
-- title:
--   PT: exists anti equiv
-- statement:
--   The PT construction uses the exists anti equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/HypothesesAtTripleAlg.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/HypothesesAtTripleAlg.lean#L77-L89

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix
open GlobalTheory.WeilM
variable {k : Type} [Field k] {K : Type} [CommRing K] [Algebra k K] {c : K →ₐ[k] K}

theorem PositivityTheory.ThK.PT.exists_anti_equiv (a' r : ℕ) : ∃ e : Fin a' ⊕ (Fin r ⊕ Fin r) ≃ Fin (a' + 2 * r),
    (anti K (a' + 2 * r)).submatrix e e = Matrix.fromBlocks (anti K a') 0 0 (Matrix.fromBlocks 0 1 1 0) := by sorry
