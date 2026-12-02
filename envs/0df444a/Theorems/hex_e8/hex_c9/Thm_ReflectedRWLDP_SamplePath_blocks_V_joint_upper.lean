-- Prove2me | Theorems.hex_e8.hex_c9.Thm_ReflectedRWLDP_SamplePath_blocks_V_joint_upper
-- name    : ReflectedRWLDP.SamplePath.blocks_V_joint_upper
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:26:23.258164+00:00
-- url     : https://prove2.me/theorems/e8c9a0cf-b36d-580d-b523-1513cd93dc2d
-- title:
--   Finite-dimensional upper bound for the increments of $\bar Z_n+\bar S_n$
-- statement:
--   This is the finite-dimensional upper bound behind the upper half of the LDP of $\bar Z_n+\bar S_n$ in the proof of Theorem 2.1 of Bazhba–Blanchet–Rhee–Zwart. There it is obtained from the joint LDP of $(\bar Z_n,\bar S_n)$ with rate $I_Z+I_S$ followed by the contraction $(\xi,\zeta)\mapsto\xi+\zeta$.
--
--   Let $X$ be the reflected random walk started at $0$, with regeneration times $T_0=0<T_1<\dots$, renewal counting process $N(t)$, busy-period areas $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$, and area of the incomplete last cycle
--   $$
--   V_n=\sum_{i=T_{N(n)}+1}^{n}X_i^p .
--   $$
--   Let $\alpha=1/(1+p)$, let $\lambda$ be the regenerative mean, and let $B^*_0$ be the constant of Proposition 4.1. Fix a grid $0=t_0<t_1<\dots<t_k=1$ with $k\ge1$, and put
--   $$
--   x^{(n)}_i=\frac1n\sum_{j=N(nt_{i-1})+1}^{N(nt_i)}W_j\quad(1\le i\le k),\qquad
--   y^{(n)}=\Bigl(x^{(n)}_1,\dots,x^{(n)}_{k-1},\ x^{(n)}_k+\frac{V_n}{n}\Bigr)\in\mathbb R^k_+ .
--   $$
--   The coordinates of $y^{(n)}$ are exactly the increments of $\bar Z_n+\bar S_n$ over the grid. Then for every closed set $F\subseteq\mathbb R^k_+$,
--
--   $$
--   \limsup_{n\to\infty}\frac1{n^\alpha}\log P\bigl(y^{(n)}\in F\bigr)\le-\inf_{x\in F}I_{\mathbf t}(x),
--   $$
--
--   where $I_{\mathbf t}(x)=B^*_0\sum_{i=1}^k(x_i-\lambda\Delta t_i)^\alpha$ if $x_i\ge\lambda\Delta t_i$ for all $i$, and $I_{\mathbf t}(x)=\infty$ otherwise, as in (3.7).
--
--   Adding $V_n/n$ to the last block does not change the rate. A joint deviation of the blocks and of $V_n/n$ costs $I_{\mathbf t}(x')+B^*_0v^\alpha$, and since $u\mapsto u^\alpha$ is subadditive this is at least $I_{\mathbf t}(x'+v e_k)$. This bound is the finite-dimensional input to the $M_1'$ upper bound for $\bar Z_n+\bar S_n$.
--
--   **Formalization Note** The event $\{y^{(n)}\in F\}$ is written as the existence of $x\in F$ whose coordinates equal those of $y^{(n)}$, where `blockVec` is the block vector of Lemmas 3.2–3.3 and $V_n/n$ is added to the coordinate $i=k-1$ (0-indexed).
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 17, proof of Theorem 2.1 (joint LDP of (Z̄_n, S̄_n) with rate I_Z + I_S and contraction), in its finite-dimensional form with the rate I_t of Lemma 3.3, (3.7), p. 12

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

/-- Finite-dimensional upper bound for `Z̄_n + S̄_n` (proof of Theorem 2.1, p. 17): for a grid
`0 = t₀ < t₁ < ⋯ < t_k = 1` and a closed `F ⊆ ℝ^k_+`, the block vector of `Z̄_n` with `V_n / n` added
to its last block satisfies `limsup_n n^{−α} log P(· ∈ F) ≤ −inf_F I_𝐭`. -/
theorem blocks_V_joint_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (k : ℕ) (hk : 0 < k) (t : Fin (k + 1) → ℝ)
    (ht0 : t 0 = 0) (ht : StrictMono t) (hlast : t (Fin.last k) = 1) (F : Set (NonnegVec k))
    (hF : MFGLimit.LDP.IsClosedD edist F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∃ x ∈ F, ∀ i : Fin k, x.1 i = (blockVec U p t n ω).1 i +
          (if (i : ℕ) + 1 = k then (n : ℝ)⁻¹ * V (chain U ω) p n else 0)})) atTop ≤
      -(((⨅ x ∈ F, rateBlock P U p t x : ℝ≥0∞)) : EReal) := by
  sorry

end ReflectedRWLDP.SamplePath
