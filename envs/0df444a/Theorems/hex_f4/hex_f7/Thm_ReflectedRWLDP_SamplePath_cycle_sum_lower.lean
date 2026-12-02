-- Prove2me | Theorems.hex_f4.hex_f7.Thm_ReflectedRWLDP_SamplePath_cycle_sum_lower
-- name    : ReflectedRWLDP.SamplePath.cycle_sum_lower
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:46.042161+00:00
-- url     : https://prove2.me/theorems/f4f7c19d-7f26-5ae0-8f10-eaecaf433436
-- title:
--   Lower bound for $P(\sum_{j\le ns}W_j\ge na)$
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ under the standing assumptions of the paper. Let $T_0=0<T_1<T_2<\cdots$ be its successive return times to $0$, and for $j\ge1$ put $\tau_j=T_j-T_{j-1}$ and $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$. The pairs $(\tau_j,W_j)$ are i.i.d. Let $N(t)=\sup\{j: T_j\le t\}$ be the associated renewal counting process, and let $\alpha=1/(1+p)$.
--
--   **Statement.** For every $s>0$ and every real $a$,
--   $$
--   \liminf_{n\to\infty}\frac1{n^\alpha}\log P\Big(\sum_{j=1}^{\lfloor ns\rfloor}W_j\ge na\Big)\ge -B^*_0\,\big(a-s\,EW_1\big)_+^{\alpha}.
--   $$
--
--   This is the matching lower bound from Result B.1 and Theorem 2.2, used for each block in the lower bound (3.3) of Lemma 3.2 (p. 12). It reflects the one-big-jump principle: the cheapest way to reach $na$ is for one cycle area to exceed $n(a-sEW_1)$ while the others follow the law of large numbers. The hypothesis $s>0$ is needed, since for $s=0$ the sum is empty.
--
--   **Formalization Note** Probabilities are compared on the scale $(n^\alpha)^{-1}\log$ in the extended reals.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 12, proof of Lemma 3.2 (lower bound (3.3), 'From Theorem 2.2, Result B.1'); Result B.1 p. 37

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- **Lower bound for the upper tail of sums of busy-period areas** (p. 12, via Result B.1 and
Theorem 2.2): for `s > 0` and real `a`,
`liminf_n n^{−α} log P(∑_{j=1}^{⌊ns⌋} W_j ≥ n a) ≥ −B*₀ (a − s E W₁)_+^α`. -/
theorem cycle_sum_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ)
    (p : ℝ) (h : Standing P U p) (s a : ℝ) (hs : 0 < s) :
    -((Bstar P U p 0 * ENNReal.ofReal
          ((max (a - s * (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal) 0) ^ alpha p) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal (n * a) ≤
          ∑ j ∈ Finset.Ioc 0 ⌊(n : ℝ) * s⌋₊, W (chain U ω) p j})) atTop := by
  sorry

end ReflectedRWLDP.SamplePath
