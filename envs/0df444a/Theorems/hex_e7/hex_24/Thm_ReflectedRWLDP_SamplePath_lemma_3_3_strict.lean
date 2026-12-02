-- Prove2me | Theorems.hex_e7.hex_24.Thm_ReflectedRWLDP_SamplePath_lemma_3_3_strict
-- name    : ReflectedRWLDP.SamplePath.lemma_3_3_strict
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:19:43.625104+00:00
-- url     : https://prove2.me/theorems/e724d0fb-5844-555f-be24-9a7b9ba296bb
-- title:
--   Lemma 3.3 (strict times) — LDP of the grid blocks of $\bar Z_n$ in $\mathbb R^k_+$
-- statement:
--   This is Lemma 3.3 of Bazhba, Blanchet, Rhee and Zwart, *Sample-path large deviations for unbounded additive functionals of the reflected random walk*, for strictly increasing times.
--
--   Let $X$ be the reflected random walk under the standing assumptions, $\alpha=1/(1+p)$, with busy-period areas $W_j$ and $N(m)$ the number of returns to $0$ up to time $m$. Fix $k\ge1$ and times $0=t_0<t_1<\dots<t_k\le 1$, and write $\Delta t_i=t_i-t_{i-1}$. Then the block vector
--   $$\Bigl(\frac1n\sum_{j=1}^{N(nt_1)}W_j,\ \dots,\ \frac1n\sum_{j=N(nt_{k-1})+1}^{N(nt_k)}W_j\Bigr)$$
--   satisfies the LDP in $\mathbb R^k_+$ with speed $n^\alpha$ and good rate function
--   $$I_{\mathbf t}(x)=\begin{cases}\mathcal B_0^*\sum_{i=1}^k(x_i-\lambda\Delta t_i)^\alpha,& x_i\ge\lambda\Delta t_i\ \forall i,\\ \infty,&\text{otherwise.}\end{cases}$$
--
--   The paper states Lemma 3.3 for $0=t_0\le t_1<\dots<t_k$. When $t_1=t_0$, the first block is identically $0$ while $I_{\mathbf t}$ is finite at points with $x_1>0$, so the LDP lower bound fails for open sets such as $\{x_1\in(1,2)\}$. The strict version recorded here is the one the proofs of Lemmas 3.4 and 3.7 use (for instance on the uniform grids $t_i=i/k$).
--
--   **Formalization Note** $\mathbb R^k_+$ carries the sup distance (`edist`). The block vector is `blockVec` and the rate is `rateBlock`.
-- source:
--   Bazhba–Blanchet–Rhee–Zwart, arXiv:2003.14381v3, Lemma 3.3 (p. 12), rate (3.7), restricted to t_1 > 0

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

/-- **Lemma 3.3** (p. 12) for strictly increasing times `0 = t₀ < t₁ < ⋯ < t_k ≤ 1` (`k ≥ 1`): the block
vector `((1/n)∑_{j=1}^{N(nt₁)} W_j, …, (1/n)∑_{j=N(nt_{k−1})+1}^{N(nt_k)} W_j)` satisfies the LDP in `ℝ^k_+`
with speed `n^α` and the good rate function `I_𝐭` of (3.7). (With `t₁ = t₀` the first block vanishes
identically and the lower bound fails, so `t₁ > 0` is required.) -/
theorem lemma_3_3_strict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (k : ℕ) (hk : 0 < k) (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0)
    (ht : StrictMono t) (hlast : t (Fin.last k) ≤ 1) :
    SatisfiesLDP P (blockVec U p t) edist (fun n => (n : ℝ) ^ alpha p) (rateBlock P U p t) ∧
      MFGLimit.LDP.IsGoodRate edist (rateBlock P U p t) := by sorry

end ReflectedRWLDP.SamplePath
