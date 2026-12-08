-- Prove2me | Theorems.hex_dc.hex_84.Thm_PlanckThermal_eq_G6
-- name    : PlanckThermal.eq_G6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:52.935784+00:00
-- url     : https://prove2.me/theorems/dc84e391-5dc0-56c2-905c-cd79165b6dd1
-- title:
--   Eq. (G.6) — constant coupling: $p(t)\to\frac12-\frac1\pi\mathrm{Im}\,\Psi\big(\frac12+\frac\beta{2\pi}(\frac{g^2}2+iE)\big)$ at rate $e^{-g^2t/2}$
-- statement:
--   In units $\hbar=1$, let $g>0$ be a constant coupling, $\beta>0$, $E\in\mathbb R$, $p(0)\in[0,1]$, and $p(t)$ the expression (G.4) with $g(t)\equiv g$. Let
--
--   $$
--   p_\infty=\int_{-\infty}^{+\infty}\frac{d\Omega}{\pi}\,f_\beta(\Omega)\,\frac{g^2/2}{g^4/4+(E-\Omega)^2}.
--   $$
--
--   Then
--
--   1. $p(t)\to p_\infty$ as $t\to\infty$;
--   2. the convergence is as fast as $e^{-g^2t/2}$: $|p(t)-p_\infty|\le C\,e^{-g^2t/2}$ for some constant $C$ and all $t\ge0$;
--   3. $\displaystyle p_\infty=\frac12-\frac1\pi\,\mathrm{Im}\,\Psi\Big(\frac12+\frac\beta{2\pi}\Big(\frac{g^2}2+iE\Big)\Big)$, $\Psi$ the digamma function.
--
--   The limit differs from the desired thermal occupation $f_\beta(E)$: a strongly coupled machine is fast but thermalizes to the wrong state.
--
--   Differences from the source:
--   - reading: $p(t)$, the occupation of the dot in the resonant-level model → the expression (G.4) for $p(t)$, taken as a definition; reason: the paper derives (G.4) "following Ref. [33]" in a wide-band thermodynamic limit it does not spell out
--   - reading: "converges ... as fast as $e^{-g^2t/2}$" → $|p(t)-p_\infty|\le Ce^{-g^2t/2}$ for some $C$ and all $t\ge0$; reason: the usual meaning of a convergence rate
--   - encoding: Fermi–Dirac distribution and units → $f_\beta(\Omega)=1/(1+e^{\beta\Omega})$, $\hbar=1$; $\Psi$ is Mathlib's `Complex.digamma` $=\Gamma'/\Gamma$; reason: as in (G.4)
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (G.6), p. SM 13 (PDF p. 20)

import Mathlib
import Definitions.hex_ca.hex_8a.Def_PlanckThermal_ResonantLevel

open MeasureTheory Filter Topology

namespace PlanckThermal

/-- **Eq. (G.6)** (resonant level with constant coupling, p. SM 13; units `ℏ = 1`). For a
constant coupling `g > 0`, `β > 0`, `E ∈ ℝ` and `p(0) ∈ [0, 1]`, let `p(t)` be the expression (G.4).
With `p_∞ = ∫ dΩ/π f_β(Ω) (g²/2)/(g⁴/4 + (E − Ω)²)`:
(a) `p(t) → p_∞` as `t → ∞`;
(b) the convergence is as fast as `e^{−g²t/2}`: `|p(t) − p_∞| ≤ C e^{−g²t/2}` for some `C` and all
`t ≥ 0`;
(c) `p_∞ = 1/2 − (1/π) Im Ψ(1/2 + (β/2π)(g²/2 + iE))`, `Ψ` the digamma function. -/
theorem eq_G6 (g β E p0 : ℝ) (hg : 0 < g) (hβ : 0 < β) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    let p : ℝ → ℝ := fun t => occupation (fun _ => g) β E p0 t
    let pInf : ℝ := ∫ Ω : ℝ, 1 / Real.pi * fermiDirac β Ω * ((g ^ 2 / 2) / (g ^ 4 / 4 + (E - Ω) ^ 2))
    Tendsto p atTop (𝓝 pInf) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |p t - pInf| ≤ C * Real.exp (-(g ^ 2 / 2) * t)) ∧
    pInf = 1 / 2 - 1 / Real.pi *
      (Complex.digamma (1 / 2 + ((β / (2 * Real.pi) : ℝ) : ℂ) *
        (((g ^ 2 / 2 : ℝ) : ℂ) + Complex.I * (E : ℂ)))).im := by sorry

end PlanckThermal
