-- Prove2me | Theorems.hex_f5.hex_7c.Thm_Young_Hybrid_sum_norm_cPrim_le
-- name    : Young.Hybrid.sum_norm_cPrim_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:35.073777+00:00
-- url     : https://prove2.me/theorems/f57ccba8-837c-5812-8efc-d85674e0165c
-- title:
--   Lemma 4.5, size
-- statement:
--   **Lemma 4.5, size**: $Σ_u |c(u)| \le  \tau (q)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimDetect`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PrimDetect.lean#L149-L175

import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]

theorem Young.Hybrid.sum_norm_cPrim_le (q : ℕ) [NeZero q] :
    ∑ u : (ZMod q)ˣ, ‖cPrim q u‖ ≤ (q.divisors.card : ℝ) := by sorry
