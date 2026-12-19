-- Prove2me | Theorems.hex_df.hex_6a.Thm_SFTvsICL_proposition_f_3_v2
-- name    : SFTvsICL.proposition_f_3_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:21.317227+00:00
-- url     : https://prove2.me/theorems/df6a2b62-6a0f-59f0-9b0a-3d3b3a737000
-- title:
--   Proposition F.3 — anchoring: ∂_{σ̃₁}R* = ∂_q R* = 0 iff the equilibrium is pinned at type 2's separator or R* = 0; explicit sufficient conditions (corrected: constant 17 in place of 9)
-- statement:
--   Consider two types that differ only in $\tilde\sigma$. Type 1 has $\tilde\sigma_1$ and share $q$; type 2 has $\tilde\sigma_2$ and share $1-q$. Common parameters: $d>r$, $\bar\sigma\ge0$, $m,\pi,\tau>0$ (so common $\zeta$). The game has errors (4.2), $\alpha=1$, $h(x)=x^2$, $0<R_{\rm ICL}<R_{\rm SFT}$ and $p>0$. Fix $\tilde\sigma_2>0$, $q\in(0,1)$ and $0<\tilde\sigma_1<\tilde\sigma_2$, and let $R^*(\cdot,\cdot)$ give the equilibrium congestion level for $(\tilde\sigma_1',q')\in(0,\tilde\sigma_2)\times(0,1)$.
--
--   **Characterization.** $\partial_{\tilde\sigma_1}R^*=\partial_qR^*=0$ at $(\tilde\sigma_1,q)$ (both partial derivatives exist and vanish) iff one of the following holds:
--   * (F.10) $f(H^*_{\rm sep}(\tilde\sigma_2))<\sqrt{H^*_{\rm sep}(\tilde\sigma_2)-p}<e(H^*_{\rm sep}(\tilde\sigma_2))$;
--   * (F.11) $p>\max\{H^*_{\rm sep}(\tilde\sigma_1),\bar H(\tilde\sigma_1)\}$, where $\bar H(\tilde\sigma)=r\zeta^2(2R_{\rm ICL}\tilde\sigma^2)^{-1}$.
--
--   **Sufficient conditions.** (F.10) holds whenever all of the following hold:
--   * $((d-r)\tau+r\zeta)^2(24dR_{\rm SFT}p)^{-1}\le\tilde\sigma_2^2\le((d-r)\tau+r\zeta)^2(12dR_{\rm SFT}p)^{-1}$;
--   * $\tilde\sigma_1\le\tilde\sigma_2/2$;
--   * $1/\zeta\ge\frac1{(d-r)\tau}\sqrt{4drR_{\rm SFT}/R_{\rm ICL}}$;
--   * $(d-r)\tau\ge\max\{84R_{\rm SFT}^{3/2}p^{3/2},17p^{3/2}\}$;
--   * $q\le\min\{1/2,p/(2\tilde\sigma_1\sqrt{R_{\rm SFT}d})\}$.
--
--   Differences from the source:
--   - reading: '∂_{σ̃₁}R*(σ̃₁, σ̃₂, q) = ∂_q R*(σ̃₁, σ̃₂, q) = 0' → for a function R*(σ̃₁', q') giving the equilibrium level on (0, σ̃₂) × (0, 1): HasDerivAt in σ̃₁ and in q with derivative 0 at (σ̃₁, q); reason: the necessity proof assumes differentiability (p. 65); Lean's deriv would be 0 at non-differentiable points
--   - reading: two types differing only in σ̃, with separators H*_sep(σ̃); σ̃₁ divides in the q-condition → common d > r, σ̄ ≥ 0, m, π, τ > 0 (so common ζ); 0 < σ̃₁ < σ̃₂; the separators in (F.10), (F.11) are positive roots of ψ (∃ Hs); reason: H*_sep exists only when d > r (Theorem 4.3); σ̃₁ > 0 makes p/(2σ̃₁√(R_SFT d)) defined
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - correction: $(d-r)\tau\ge\max\{84R_{\rm SFT}^{3/2}p^{3/2},9p^{3/2}\}$ → the constant $9$ is replaced by $17$; reason: as printed the sufficient conditions do not imply (F.10). With $d=1$, $r=0$, $\bar\sigma=0$, $m=\pi=1$, $\tau=9$, $p=1$, $R_{\rm ICL}=1/512$, $R_{\rm SFT}=1/256$, $\tilde\sigma_1=2$, $\tilde\sigma_2=30$, $q=1/2$ all of them hold, yet $H^*_{\rm sep}(\tilde\sigma_2)=72/25$ and $\sqrt{H^*_{\rm sep}-p}=\sqrt{47/25}>5/6=e(H^*_{\rm sep})$. The proof (p. 67) checks $\sqrt{2\tilde\sigma_2^2dR_{\rm SFT}/H^*_{\rm sep}}>\sqrt{H^*_{\rm sep}-p}$ under $((d-r)\tau)^2>72p^3$, but in $e$ this term carries the weight $1-q\ge1/2$, so one needs $(d-r)\tau+r\zeta>12\sqrt2\,p^{3/2}\approx16.97\,p^{3/2}$. With $17$: by (F.18) and (F.19), $H^*_{\rm sep}\in[\tfrac32p,3p]$ and $e(H^*_{\rm sep})\ge\tfrac12\cdot\tfrac{(d-r)\tau+r\zeta}{6p}\ge\tfrac{17}{12}\sqrt p>\sqrt{2p}\ge\sqrt{H^*_{\rm sep}-p}$; the lower inequality of (F.10) follows as in the source. The characterization (first part) is unchanged
--
--   **Formalization Note.** This statement supersedes `SFTvsICL.proposition_f_3`, whose sufficient conditions were stated with the printed constant $9$ and were disproved. It has not been machine-checked; the disproof did not concern the characterization, which is restated unchanged.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition F.3, p. 64 (full version of Proposition 4.8, pp. 23–24)

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set
open scoped NNReal

/-- **Proposition F.3** (arXiv:2607.14371v1, p. 64; full version of Proposition 4.8, pp. 23–24).
Two types differing only in `σ̃` (type 1: `σ̃₁`, share `q`; type 2: `σ̃₂`, share `1 − q`; common
`d > r`, `σ̄, m, π, τ`, so common `ζ`), errors (4.2), `α = 1`, `h(x) = x²`, `R_SFT > R_ICL`. Fix
`σ̃₂ > 0`, `q ∈ (0, 1)`, `0 < σ̃₁ < σ̃₂`, and let `R*(σ̃₁', q')` be the equilibrium congestion level
for `σ̃₁' ∈ (0, σ̃₂)`, `q' ∈ (0, 1)`. Then `∂_{σ̃₁}R* = ∂_q R* = 0` at `(σ̃₁, q)` (both partial
derivatives exist and vanish) iff either
(F.10) `f(H*_sep(σ̃₂)) < √(H*_sep(σ̃₂) − p) < e(H*_sep(σ̃₂))`, or
(F.11) `p > max{H*_sep(σ̃₁), H̄(σ̃₁)}`, `H̄(σ̃) = rζ²(2R_ICLσ̃²)⁻¹`.
Moreover, (F.10) holds whenever
`((d − r)τ + rζ)²(24dR_SFTp)⁻¹ ≤ σ̃₂² ≤ ((d − r)τ + rζ)²(12dR_SFTp)⁻¹`, `σ̃₁ ≤ σ̃₂/2`,
`1/ζ ≥ (1/((d − r)τ))√(4drR_SFT/R_ICL)`, `(d − r)τ ≥ max{84R_SFT^{3/2}p^{3/2}, 17p^{3/2}}` and
`q ≤ min{1/2, p/(2σ̃₁√(R_SFT d))}`.

Corrected version: the constant `9` in the sufficient conditions is replaced by `17`. As printed
the sufficient conditions do not imply (F.10): `d = 1`, `r = 0`, `τ = 9`, `p = 1`, `R_ICL = 1/512`,
`R_SFT = 1/256`, `σ̃₁ = 2`, `σ̃₂ = 30`, `q = 1/2` satisfy them, but `√(H*_sep − p) = √(47/25) > 5/6 =
e(H*_sep)`. -/
theorem proposition_f_3_v2 (t : UserType) (hd : 0 < t.d) (hr : 0 ≤ t.r) (hrd : t.r < t.d)
    (hsb : 0 ≤ t.sigbar) (hm : 0 < t.m) (hpi : 0 < t.piv) (htau : 0 < t.tau) (RI RS p : ℝ)
    (hRI : 0 < RI) (hRS : RI < RS) (hp : 0 < p) (s1 s2 q : ℝ) (hs2 : 0 < s2) (hs1 : 0 < s1)
    (hs12 : s1 < s2) (hq : 0 < q) (hq1 : q < 1) (Rf : ℝ → ℝ → ℝ)
    (hRf : ∀ s ∈ Ioo 0 s2, ∀ q' ∈ Ioo (0 : ℝ) 1, ∃ (π : ProbabilityTheory.Kernel (Fin 2) Action)
      (R : ℝ≥0), (twoGame (t.setSigt s) (t.setSigt s2) q' RI RS p).IsEquilibrium π R ∧
        (R : ℝ) = Rf s q') :
    let t1 := t.setSigt s1
    let t2 := t.setSigt s2
    let e := eFun t1 t2 q RS
    let f := fFun t1 t2 q RI RS
    ((HasDerivAt (fun s => Rf s q) 0 s1 ∧ HasDerivAt (fun q' => Rf s1 q') 0 q) ↔
      ((∃ Hs, IsSepRoot t2 RI RS Hs ∧ f Hs < Real.sqrt (Hs - p) ∧ Real.sqrt (Hs - p) < e Hs) ∨
        (∃ Hs1, IsSepRoot t1 RI RS Hs1 ∧ max Hs1 (Hbar t1 RI) < p))) ∧
    (((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (24 * t.d * RS * p) ≤ s2 ^ 2 ∧
      s2 ^ 2 ≤ ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (12 * t.d * RS * p) ∧
      s1 ≤ s2 / 2 ∧
      1 / ((t.d - t.r) * t.tau) * Real.sqrt (4 * t.d * t.r * RS / RI) ≤ 1 / t.zeta ∧
      max (84 * RS ^ ((3 : ℝ) / 2) * p ^ ((3 : ℝ) / 2)) (17 * p ^ ((3 : ℝ) / 2)) ≤
        (t.d - t.r) * t.tau ∧
      q ≤ min (1 / 2) (p / (2 * s1 * Real.sqrt (RS * t.d))) →
      ∃ Hs, IsSepRoot t2 RI RS Hs ∧ f Hs < Real.sqrt (Hs - p) ∧ Real.sqrt (Hs - p) < e Hs) := by sorry

end SFTvsICL
