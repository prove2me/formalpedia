-- Prove2me | Theorems.hex_f2.hex_20.Thm_GlobalTheory_HTOrderTrace_matrix_basis_repr
-- name    : GlobalTheory.HTOrderTrace.matrix_basis_repr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:59.412195+00:00
-- url     : https://prove2.me/theorems/f220f462-df29-5979-a774-301b760898fb
-- title:
--   HTOrder Trace: matrix basis repr
-- statement:
--   The HTOrder Trace construction uses the matrix basis repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerate.lean#L72-L76

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HTOrderTrace

theorem GlobalTheory.HTOrderTrace.matrix_basis_repr {ι R A : Type} [CommRing R] [AddCommGroup A] [Module R A] (m : ℕ) (b : Module.Basis ι R A)
    (M : Matrix (Fin m) (Fin m) A) (i j : Fin m) (k : ι) :
    (b.matrix (Fin m) (Fin m)).repr M (i, j, k) = b.repr (M i j) k := by sorry
