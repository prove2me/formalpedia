-- Prove2me | Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
-- name    : HKOT23.PermutationTrace.trace_permutation_sum_local
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:12.725154+00:00
-- url     : https://prove2.me/theorems/e5f0f150-94e6-5d56-bd46-9b579b23e8d9
-- title:
--   Trace of the tensor permutation sum is a rising factorial
-- statement:
--   For all $d,r\in\mathbb N$, the tensor permutation operators $P_\pi$ on $(\mathbb C^d)^{\otimes r}$ satisfy
--   $$\sum_{\pi\in S_r}\operatorname{tr}(P_\pi)=\prod_{j=0}^{r-1}(d+j),$$
--   with the real product viewed as a complex scalar. This computes the normalization constant in the symmetric pure Haar tensor moment formula.
-- source:
--   Local Lean source: `Solutions/HKOT23PermutationTraceRecurrence.lean`, lines 109–119 (module `Solutions.HKOT23PermutationTraceRecurrence`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_f1.hex_8d.Def_HKOT23Verified_HKOT23PermutationTraceRecurrence
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
namespace HKOT23.PermutationTrace
end HKOT23.PermutationTrace
open HKOT23.PermutationTrace
open IncoherentPurity.Adaptive (permutationOp)
attribute [local instance] Classical.propDecidable Classical.decEq

theorem HKOT23.PermutationTrace.trace_permutation_sum_local (d r : ℕ) :
    (∑ π : Equiv.Perm (Fin r),(permutationOp d r π).trace)=
      ((∏ j : Fin r,((d:ℝ)+(j:ℕ)) : ℝ):ℂ) := by sorry
