-- Prove2me | Theorems.hex_fe.hex_75.Thm_FuzzyExtractors_ImprovedJSFull_lasVegas_transfer
-- name    : FuzzyExtractors.ImprovedJSFull.lasVegas_transfer
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T04:38:35.062254+00:00
-- url     : https://prove2.me/theorems/fe75fdb8-5dbf-5e55-83f1-337fbf5e4b84
-- title:
--   Las Vegas repetition on three local binary tapes with tail-sum expected cost
-- statement:
--   Let $N(x)$ be a polynomial-time unary length function and $T(x,v)$ a polynomial-time partial-answer test returning either a bit string or an explicit failure symbol. Both use deterministic binary multitape machines. A single finite three-tape randomized program implements the following guarantee on every input $x$ such that $N(x)>0$ and at most half of the length-$N(x)$ seeds fail.
--
--   * Its tail-sum expected number of instructions is at most $C(|x|+1)^d$, with $C,d$ independent of $x$.
--   * For every coin stream and every first halt, the output read from the output tape is the answer $T(x,v)$ for some length-$N(x)$ seed $v$.
--
--   The input condition only restricts the guarantee, so the source algorithms may handle malformed inputs arbitrarily within their time bounds. The target consumes fresh independent bits at every instruction, including deterministic instructions. No independence of the runtime and the emitted answer is assumed.
-- source:
--   Auxiliary probabilistic simulation lemma for the computational recovery obligation https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62 of Construction 5, Theorem 6.1 (Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22). The precise source and target are the Complexitylib 0ebd467 binary multitape model and FuzzyExtractors.ImprovedJSFull.Computation. The compiler statement is specific to these two models.

import Mathlib
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic

open FuzzyExtractors.ImprovedJSFull
open Turing Turing.MultiTapeTM

theorem FuzzyExtractors.ImprovedJSFull.lasVegas_transfer (N : Bits → ℕ) (trial : Bits × Bits → Option Bits)
    (hN : ComputableInPolyTime N encBits encUnary)
    (ht : ComputableInPolyTime trial (encPair encBits encBits) (encOption encBits)) :
    ∃ (A : Program) (C d : ℕ), 0 < C ∧ ∀ x : Bits, 0 < N x →
      (∑ v : Fin (N x) → Bool, if trial (x,List.ofFn v) = none then (1:ℝ) else 0) /
        (2:ℝ)^(N x) ≤ 1/2 →
      expectedSteps A x ≤ (↑(C*(x.length+1)^d) : ENNReal) ∧
      ∀ c j, firstHalt A x c j → ∃ seed : Bits, seed.length = N x ∧
        trial (x,seed) = some (readOutput (run A x c j) j) := by sorry
