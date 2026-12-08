-- Prove2me | Theorems.hex_ff.hex_be.Thm_TCS500_Atlas_TCS6578
-- name    : TCS500.Atlas.TCS6578
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.213016+00:00
-- url     : https://prove2.me/theorems/ffbea704-879c-5af2-ab40-73fc2325fcd5
-- title:
--   Smale’s seventh problem (TCS-6578)
-- statement:
--   Do there exist real constants $C,K>0$, an integer $k\ge1$, and one deterministic real-number algorithm $A$ in the model below such that, for every integer $N\ge2$, $A(N)$ outputs distinct points $x_1,\ldots,x_N\in S^2$ in at most $KN^k$ operations and satisfies $E_N(x_1,\ldots,x_N)\le E_N^{\ast}+C\ln N$?
--
--   Let $S^2=\{x\in\mathbb R^3:x_1^2+x_2^2+x_3^2=1\}$. For distinct points define $E_N(x_1,\ldots,x_N)=-\sum_{i\ne j}\ln\|x_i-x_j\|_2$, counting ordered pairs; configurations with collisions have energy $+\infty$. Let $E_N^{\ast}$ be the infimum over all $N$-tuples on $S^2$. Here $\ln$ is the natural logarithm and $\|\cdot\|_2$ is Euclidean distance. Use one deterministic finite real-arithmetic program with a fixed finite list of real constants independent of $N$. The machine has exact real registers, finite control and tapes; each scalar copy, addition, subtraction, multiplication, division by a nonzero register, sign test, or tape movement costs one operation. It may allocate storage, charging the operations that use it, and has no primitive logarithm, square root, floor, randomness or optimization oracle. The input integer $N$ is supplied as one exact real value. Output is the explicit list of $3N$ coordinates, all required to lie exactly on the sphere. Time is polynomial in $N$, not in $\log N$; this is a real-number computation model, not a bit-cost model. The energy inequality is a mathematical condition on the output, and the machine need not evaluate that energy.
--
--   Give a complete Lean-checked proof of the existence of one permitted real-arithmetic program and constants $C,K,k$, independent of $N$, satisfying both the time and energy guarantees for every integer $N\ge2$, or prove in Lean that no such program and constants exist. The output must lie exactly on the sphere. Expected energy under a distribution, finitely many solved cardinalities, or a larger asymptotic additive error does not meet this criterion.
-- source:
--   TCS-6578, Smale’s seventh problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6578. Oren Yakir; joint work with Marcus Michelen Logarithmic energy for zeros of random polynomials, Rennes talk, June 2023; slides 2–7: problem, asymptotic energy and fluctuations https://www.lebesgue.fr/sites/default/files/inline-files/Yakir.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RealPrograms.lean (Atlas500.B.tcs6578).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6578 :
    Atlas500.B.tcs6578 := by sorry
