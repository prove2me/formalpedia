-- Prove2me | Theorems.hex_ef.hex_55.Thm_OAI_EntropyRateDimension_BallRatios_ae_logRatio_limit
-- name    : OAI.EntropyRateDimension.BallRatios.ae_logRatio_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:46:28.176883+00:00
-- url     : https://prove2.me/theorems/ef55312f-e6ed-4386-8c25-fa83b835b255
-- title:
--   Log ball ratios converge to the log density
-- statement:
--   For measures $\mu,\nu$ on $\mathbb R$, let $M(x)=\sup_q\mu(\bar B(x,q))/\nu(\bar B(x,q))$ over rational radii $0<q\le1$, the log envelope $\max(0,\log M(x))$, and the log ratio $\log\bigl(\mu(\bar B(x,r))/\nu(\bar B(x,r))\bigr)$.
--
--   Let $\mu,\nu$ be finite measures on $\mathbb R$ with $\nu\le\mu$. For $\nu$-almost every $x$, the Radon–Nikodym derivative satisfies $\frac{d\mu}{d\nu}(x)\ge1$, and
--   $$
--   \lim_{r\to0^+}\log\frac{\mu(\bar B(x,r))}{\nu(\bar B(x,r))}=\log\frac{d\mu}{d\nu}(x).
--   $$
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/BallRatios.lean#L223-L239

import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
import Definitions.hex_1d.hex_7e.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound
import Definitions.hex_22.hex_e4.Def_OAI_MeasureTheory_SelfSimilar_WordTypes
import Definitions.hex_e7.hex_82.Def_OAI_MeasureTheory_SelfSimilar_DigitSumset
import Definitions.hex_64.hex_a6.Def_OAI_MeasureTheory_SelfSimilar_Bernoulli
import Definitions.hex_0c.hex_5d.Def_OAI_MeasureTheory_SelfSimilar_Coding
import Definitions.hex_aa.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_InvariantLaw
import Definitions.hex_db.hex_23.Def_OAI_MeasureTheory_SelfSimilar_BallRatios

open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.BallRatios
open scoped BigOperators ENNReal
open MeasureTheory
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

theorem OAI.EntropyRateDimension.BallRatios.ae_logRatio_limit (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν ≤ μ) : ∀ᵐ x ∂ν,
      1 ≤ (μ.rnDeriv ν x).toReal ∧
      Tendsto (logRatio μ ν x) (𝓝[>] 0) (𝓝 (Real.log (μ.rnDeriv ν x).toReal)) := by sorry
