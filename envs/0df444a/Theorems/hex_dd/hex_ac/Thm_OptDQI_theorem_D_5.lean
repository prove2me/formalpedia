-- Prove2me | Theorems.hex_dd.hex_ac.Thm_OptDQI_theorem_D_5
-- name    : OptDQI.theorem_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:50.206521+00:00
-- url     : https://prove2.me/theorems/ddacaec2-988d-5cd5-83fb-8e555d0d6407
-- title:
--   Theorem D.5 — the Full PEEA takes at most $6n$ cycles, and $6n$ is attained
-- statement:
--   Over a finite field $\mathbb F_q$, the maximum number of cycles required by the optimized synchronized Full PEEA on inputs of unequal degrees, $\deg B<\deg A=n$, is
--
--   $$
--   T_{\max}=6n:
--   $$
--
--   every such input takes at most $6n$ cycles, and some coprime input with $\deg B<\deg A=n$ takes exactly $6n$.
--
--   This fixes the length of the synchronized reversible GCD computation used in the DQI decoder.
--
--   Differences from the source:
--   - generalization: worst case over coprime inputs (Section D 1: "assuming worst-case coprime inputs") → upper bound $6n$ for every input with $\deg B<\deg A=n$; attainment by a coprime input; reason: the bound holds without coprimality ($D_k\le n$); restricted to coprime inputs it is the paper's statement
--   - encoding: "the maximum is $6n$" → upper bound for every input and attainment by some input; reason: the meaning of a maximum
--   - encoding: the number of iterations $k$ of the run → any $k$ with `IsFullRun A B k`; reason: the predicate determines $k$ uniquely
--   - encoding: $\deg 0=-1$, remainders $R_{-1}=A$, $R_0=B$, $R_i$ → integer degree `degZ` with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$; reason: Lean index shift and the paper's degree convention; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 50, Theorem D.5 and its proof

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI

open Polynomial

/-- Theorem D.5 (Cycle Bound for Full PEEA; arXiv:2510.10967v2, p. 50). Over a finite field $\mathbb F_q$
and for every $n$, the maximum number of cycles of the optimized synchronized Full PEEA on inputs of unequal
degrees $\deg B < \deg A = n$ is $T_{\max} = 6n$: every such input takes at most $6n$ cycles, and some
coprime input attains $6n$. -/
theorem theorem_D_5 {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (∀ A B : F[X], degZ A = n → degZ B < n → ∀ k : ℕ, IsFullRun A B k →
      fullCycles A B k ≤ 6 * n) ∧
    (∃ A B : F[X], degZ A = n ∧ degZ B < n ∧ IsCoprime A B ∧
      ∃ k : ℕ, IsFullRun A B k ∧ fullCycles A B k = 6 * n) := by sorry

end OptDQI
