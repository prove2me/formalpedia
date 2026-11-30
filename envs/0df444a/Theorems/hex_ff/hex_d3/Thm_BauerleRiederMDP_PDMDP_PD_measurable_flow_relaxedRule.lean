-- Prove2me | Theorems.hex_ff.hex_d3.Thm_BauerleRiederMDP_PDMDP_PD_measurable_flow_relaxedRule
-- name    : BauerleRiederMDP.PDMDP.PD.measurable_flow_relaxedRule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:47:29.893808+00:00
-- url     : https://prove2.me/theorems/ffd3c5e7-aa7b-5ed5-81c6-47c7a11a86ba
-- title:
--   The flow along a relaxed decision rule is jointly measurable
-- statement:
--   Under the continuity and compactness assumptions, let $f$ be a relaxed decision rule (a Markov kernel from $\mathbb R_+\times E$ to $U$) and write $f(x)\in R$ for the relaxed control it uses at the state $x$. Then
--   $$
--   (x,t)\ \mapsto\ \varphi^{f(x)}_t(x)
--   $$
--   is jointly measurable on $E\times\mathbb R$ (with $\varphi^\alpha_t(x)=x$ for $t\le0$). Here $E$ is second countable with its Borel $\sigma$-algebra and $U$ is compact metrizable.
--
--   This is what makes the one-step operators $T_f$ of stationary relaxed policies map measurable functions to measurable functions.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), Remark 8.2.3 and (8.7), p.250; measurability of the relaxed embedded model used in Theorem 8.2.6

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)

namespace BauerleRiederMDP.PDMDP.PD

theorem measurable_flow_relaxedRule {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace.MetrizableSpace U] [BorelSpace U] {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (f : RelaxedDecisionRule E U) :
    Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2 := by sorry

end BauerleRiederMDP.PDMDP.PD
