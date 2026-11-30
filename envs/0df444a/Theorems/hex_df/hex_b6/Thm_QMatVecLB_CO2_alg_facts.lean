-- Prove2me | Theorems.hex_df.hex_b6.Thm_QMatVecLB_CO2_alg_facts
-- name    : QMatVecLB.CO2.alg_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:34.102223+00:00
-- url     : https://prove2.me/theorems/dfb65feb-6138-5d6c-aa5b-48590057ba8b
-- title:
--   Basic properties of the outcome law
-- statement:
--   For every $t$-query algorithm $\mathcal A$ for the function oracle and every $n\times n$ matrix $A$, the outcome probabilities $P_A(z)$ on the hard instance $f_A$ sum to $1$:
--   $$\sum_z P_A(z)=1 .$$
--   Moreover, for each outcome $z$ the map $A\mapsto P_A(z)$ is measurable.
--
--   The first claim holds because gates are unitary and the oracle multiplies amplitudes by unimodular phases.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Section 2 (query model)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem alg_facts {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) :
    (∀ A : RMat n, ∑ z, outProb alg A z = 1) ∧
    (∀ z, Measurable (fun A : RMat n => outProb alg A z)) := by sorry

end QMatVecLB.CO2
