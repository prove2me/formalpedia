-- Prove2me | Theorems.hex_e3.hex_4e.Thm_LateralTheory_CohomologicalPurity_range_fin_succ
-- name    : LateralTheory.CohomologicalPurity.range_fin_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:37.848491+00:00
-- url     : https://prove2.me/theorems/e34e2f51-4144-5e7d-a45a-c1e9f262bea1
-- title:
--   Cohomological Purity: range fin succ
-- statement:
--   The Cohomological Purity construction uses the range fin succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L64-L74

import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.range_fin_succ {A : Type} {r : ℕ} (x : Fin (r + 1) → A) :
    Set.range x = Set.range (fun k : Fin r => x k.castSucc) ∪ {x (Fin.last r)} := by sorry
