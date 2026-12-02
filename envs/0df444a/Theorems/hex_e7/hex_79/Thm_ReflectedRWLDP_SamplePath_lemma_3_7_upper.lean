-- Prove2me | Theorems.hex_e7.hex_79.Thm_ReflectedRWLDP_SamplePath_lemma_3_7_upper
-- name    : ReflectedRWLDP.SamplePath.lemma_3_7_upper
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:02:08.236251+00:00
-- url     : https://prove2.me/theorems/e779e35d-3a6f-521d-a5c7-7c1cd41cf5b9
-- title:
--   Lemma 3.7 (upper bound) — $\limsup n^{-\alpha}\log P(\bar Z_n\in F)\le-\inf_F I_Z$ for $M_1'$-closed $F$
-- statement:
--   This is the upper-bound half of Lemma 3.7 of Bazhba, Blanchet, Rhee and Zwart, *Sample-path large deviations for unbounded additive functionals of the reflected random walk*.
--
--   Let $X$ be the reflected random walk $X_{k+1}=(X_k+U_k)^+$, $X_0=0$, driven by i.i.d. increments $U_k$ with negative mean (the standing assumptions 2.1–2.3, $p>0$, $\alpha=1/(1+p)$). Let $T_1<T_2<\dots$ be its successive returns to $0$, $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$ the area of the $j$-th busy period, $N(m)$ the number of returns up to time $m$, and
--   $$\bar Z_n(t)=\frac1n\sum_{j=1}^{N(\lfloor nt\rfloor)}W_j,\qquad t\in[0,1].$$
--   For every set $F\subseteq\mathbb D[0,1]$ that is closed for the $M_1'$ metric $d_{M_1'}$,
--   $$\limsup_{n\to\infty}\frac{1}{n^\alpha}\log \mathbf P(\bar Z_n\in F)\le-\inf_{\xi\in F}I_Z(\xi),$$
--   where $I_Z(\xi)=\mathcal B_0^*\sum_{t:\,\xi(t)\neq\xi(t-)}(\xi(t)-\xi(t-))^\alpha$ when $\xi\in\mathbb D^{(\lambda)}[0,1]$ (that is, $\xi(t)=\lambda t+\zeta(t)$ with $\zeta$ a nondecreasing pure-jump path, $\zeta(0)\ge0$, and $\xi(0-)=0$), and $I_Z(\xi)=\infty$ otherwise.
--
--   Together with the matching lower bound and the goodness of $I_Z$, this gives the sample-path LDP of Lemma 3.7. That LDP is the main input to the proof of Theorem 2.1.
--
--   **Formalization Note** Probabilities of events $\{\bar Z_n\in F\}$ are taken with the outer measure, and logarithms are in `EReal` with $\log 0=-\infty$.
-- source:
--   Bazhba–Blanchet–Rhee–Zwart, Sample-path large deviations for unbounded additive functionals of the reflected random walk, arXiv:2003.14381v3, Lemma 3.7 (p. 15) with I_Z of (3.13) (p. 14) = I_Y of (2.1) (p. 6)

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

/-- **Lemma 3.7, upper bound** (p. 15). For every `M₁′`-closed `F ⊆ 𝔻[0,1]`,
`limsup_n n^{−α} log P(Z̄_n ∈ F) ≤ −inf_{ξ ∈ F} I_Z(ξ)`, with `I_Z = I_Y` (`rateY`, (3.13)). -/
theorem lemma_3_7_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (F : Set (DPath 1)) (hF : MFGLimit.LDP.IsClosedD dM1 F) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Zbar U p n ω ∈ F})) atTop ≤
      -(((⨅ ξ ∈ F, rateY P U p ξ : ℝ≥0∞)) : EReal) := by sorry

end ReflectedRWLDP.SamplePath
