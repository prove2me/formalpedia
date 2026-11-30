-- Prove2me | Theorems.hex_f6.hex_63.Thm_GlobalTheory_TraceDetSplit_det_aeval
-- name    : GlobalTheory.TraceDetSplit.det_aeval
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:05:41.682371+00:00
-- url     : https://prove2.me/theorems/f6631ed8-b1cd-407b-b846-64c72a029432
-- title:
--   Trace Det Split: det aeval
-- statement:
--   The Trace Det Split construction uses the det aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyLeftMulBasis.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyLeftMulBasis.lean#L21-L39

import Mathlib
import Definitions.hex_22.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyLeftMulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TraceDetSplit

theorem GlobalTheory.TraceDetSplit.det_aeval {E : Type} [Field E] {n : ℕ} (N : Matrix (Fin n) (Fin n) E) (p : E[X])
    (hp : p.Monic) :
    (aeval N p).det = (-1) ^ (n * p.natDegree) * resultant p N.charpoly := by sorry
