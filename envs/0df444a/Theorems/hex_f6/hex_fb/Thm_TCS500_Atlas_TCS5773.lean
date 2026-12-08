-- Prove2me | Theorems.hex_f6.hex_fb.Thm_TCS500_Atlas_TCS5773
-- name    : TCS500.Atlas.TCS5773
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:10.274487+00:00
-- url     : https://prove2.me/theorems/f6fb13ce-367d-553f-a4be-c8f690421f3e
-- title:
--   Skolem problem (TCS-5773)
-- statement:
--   Is there a single deterministic Turing machine which, for every input consisting of an integer $k\ge1$, integer coefficients $c_0,\ldots,c_{k-1}$, and integer initial values $u_0,\ldots,u_{k-1}$, halts and correctly decides whether $u_t=0$ for some integer $t\ge0$, where the infinite sequence is uniquely defined by
--
--   $$
--   u_{t+k}=\sum_{j=0}^{k-1}c_j u_{t+j}\qquad(t=0,1,2,\ldots)?
--   $$
--
--    The order $k$ is part of the input and is unrestricted; no time or space bound is requested.
--
--   Use input alphabet $\{0,1,+,-,\#\}$. For a nonnegative integer $a$, let $\operatorname{bin}(a)$ be its ordinary base-two expansion without leading zeros, with $\operatorname{bin}(0)=0$. Encode an integer $z$ by a plus sign followed by $\operatorname{bin}(z)$ if $z\ge0$, and by a minus sign followed by $\operatorname{bin}(-z)$ if $z<0$; negative zero is invalid. A valid input is $\operatorname{bin}(k)$, then exactly $k$ signed coefficient fields in order, then exactly $k$ signed initial-value fields in order, separated by one $\#$ between consecutive fields, with no other symbols or trailing separator. The first field has $k\ge1$. Output 1 means that a zero occurs at some nonnegative index, including among the initial values; output 0 means that every term at a nonnegative index is nonzero. The machine must halt with one of these two outputs on every valid input and reject every malformed input with output 0. This decidable syntax convention does not affect the underlying decidability question. A deterministic Turing machine has one finite transition table, a finite alphabet and finitely many work tapes; it has no randomness, external oracle, advice or input-dependent program. The sequence values are exact integers with no bound on their magnitude, and the same fixed coefficients apply at every index. The listed recurrence need not have the smallest possible order. Coefficients and initial values may vanish, all may be zero, and $c_0=0$ is allowed; forward evolution is still uniquely defined. In particular, neither distinct characteristic roots nor a non-degeneracy assumption is promised. No upper bound on the index of a possible zero is supplied. This is a discrete-time existence-of-a-zero question, with indices $0,1,2,\ldots$; negative or real-valued indices and nonnegativity of all terms are different targets.
--
--   Supply a complete mathematically correct proof checked in Lean that such a total decision machine exists, with termination and correctness for every valid input and rejection of malformed strings, or a Lean-checked proof that no such machine exists. Equivalently, the language of valid encodings whose sequences contain a zero must be proved decidable or undecidable. A negative answer must rule out every total deterministic decider, not merely give an input on which one proposed program fails. A positive answer has to decide both the zero and zero-free cases uniformly over all orders; a semidecision procedure, a bounded-index algorithm, a theorem for a fixed order, or conditional termination under an unproved number-theoretic assumption does not settle the full target. A complexity lower bound such as NP-hardness does not prove undecidability. No polynomial bound, bound on the first zero, or enumeration of the entire zero set is required as the output.
-- source:
--   TCS-5773, Skolem problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5773. Yuri Bilu; Florian Luca; Joris Nieuwveld; Joël Ouaknine; David Purser; James Worrell Skolem Meets Schanuel, MFCS 2022, 20:1–20:15. Full abstract and §§1.1–1.3 pp. 20:2–20:4, Theorems 1/2/3: zero-set structure, minimal-order simplicity, two conditional assumptions and unconditional certificates upon termination. Original saved source excerpt retained. https://doi.org/10.4230/LIPIcs.MFCS.2022.20. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean (AtlasA.TCS5773).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS5773 :
    AtlasA.TCS5773 := by sorry
