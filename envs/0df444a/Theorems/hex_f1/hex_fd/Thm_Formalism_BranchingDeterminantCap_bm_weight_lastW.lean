-- Prove2me | Theorems.hex_f1.hex_fd.Thm_Formalism_BranchingDeterminantCap_bm_weight_lastW
-- name    : Formalism.BranchingDeterminantCap.bm_weight_lastW
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:24:00.78653+00:00
-- url     : https://prove2.me/theorems/f1fd2f1f-9fc8-45e6-b7be-ceb37ff00c0e
-- title:
--   Branching Determinant Cap: bm weight last W
-- statement:
--   The Branching Determinant Cap construction uses the bm weight last W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L191-L195

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap

theorem Formalism.BranchingDeterminantCap.bm_weight_lastW {n : ℕ} (m : Fin (n + 1) × Fin n →₀ ℕ) :
    Finsupp.weight (lastW n) m = rowDeg m (Fin.last n) := by sorry
