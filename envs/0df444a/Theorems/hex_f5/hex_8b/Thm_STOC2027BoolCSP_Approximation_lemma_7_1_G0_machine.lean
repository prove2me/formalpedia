-- Prove2me | Theorems.hex_f5.hex_8b.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_machine
-- name    : STOC2027BoolCSP.Approximation.lemma_7_1_G0_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:34.164207+00:00
-- url     : https://prove2.me/theorems/f58be443-4c2a-4009-8349-495f403657b8
-- title:
--   Lemma 7.1 (computational part): a machine computing $G_0$
-- statement:
--   Fix $k\ge5$. There are one finite bit machine and one polynomial $P$ such that for every conjunction instance $C$ (signed $k$-conjunctions on distinct variables with rational weights), the machine, run on the binary code of $C$ with an empty random tape, halts within $P(1+L)$ steps, $L$ the code length, with the code of the explicit rational interior point $G_0$ of Lemma 7.1 (entries row by row) on its output stack.
--
--   This is the "explicitly computable" assertion of Lemma 7.1, in the finite-machine model of the mission.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, Lemma 7.1, printed p. 13

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.1, computational part (printed p. 13, "explicitly computable"): for each fixed `k`,
one finite bit machine computes the code of the explicit interior point `G₀` from the code of any
conjunction instance, deterministically (empty random tape), within a fixed polynomial of the input
length. -/
theorem lemma_7_1_G0_machine (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k,
      Mach.HaltsWithin C.code [] (P.eval (1 + C.code.length)) (gramCode (G0mat C)) := by sorry

end STOC2027BoolCSP.Approximation
