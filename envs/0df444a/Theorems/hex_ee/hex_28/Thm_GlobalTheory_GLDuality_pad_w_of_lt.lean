-- Prove2me | Theorems.hex_ee.hex_28.Thm_GlobalTheory_GLDuality_pad_w_of_lt
-- name    : GlobalTheory.GLDuality.pad_w_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:12:33.973337+00:00
-- url     : https://prove2.me/theorems/ee287367-9006-4674-bfed-bd40ce8b3659
-- title:
--   GLDuality: pad w of lt
-- statement:
--   The GLDuality construction uses the pad w of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L72-L73

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
open GlobalTheory GlobalTheory.GLDuality

theorem GlobalTheory.GLDuality.pad_w_of_lt {m N : ℕ} (a : Part m) (i : Fin N) (hi : i.val < m) : (pad N a).w i = a.1 ⟨i.val, hi⟩ := by sorry
