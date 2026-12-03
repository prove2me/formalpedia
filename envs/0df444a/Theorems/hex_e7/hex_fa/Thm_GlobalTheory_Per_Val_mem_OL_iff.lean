-- Prove2me | Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff
-- name    : GlobalTheory.Per.Val.mem_OL_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:26:58.977198+00:00
-- url     : https://prove2.me/theorems/e7fa94e1-c160-5ef3-b810-e67ae3e5c4ca
-- title:
--   Val: mem OL iff
-- statement:
--   The Val construction uses the mem OL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L32-L53

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.Val
variable {l : ℕ} [Fact l.Prime]
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Per.Val.mem_OL_iff (LL : _root_.Formalism.BasicNotions.Loc.FinExt l) (x : ↥LL.1) :
    x ∈ _root_.Formalism.BasicNotions.Loc.OL LL ↔ ‖(x : _root_.Formalism.BasicNotions.Loc.Om l)‖ ≤ 1 := by sorry
