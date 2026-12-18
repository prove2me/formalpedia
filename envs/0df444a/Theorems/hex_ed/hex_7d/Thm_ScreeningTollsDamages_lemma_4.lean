-- Prove2me | Theorems.hex_ed.hex_7d.Thm_ScreeningTollsDamages_lemma_4
-- name    : ScreeningTollsDamages.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:16.447775+00:00
-- url     : https://prove2.me/theorems/ed7dd59e-b6ea-5f9b-b557-caf555e26779
-- title:
--   Lemma 4 — for a fixed piecewise-$C^2$ boundary, (15) gives the welfare-maximizing feasible $U_A$
-- statement:
--   Suppose Assumption 1 holds, $s_A, s_B > 0$, $s_A + s_B \le 1$. Fix a piecewise twice continuously differentiable boundary $z : [\underline a, \bar a] \to [\underline b, 1]$ (Section 6's normalization $\bar b = 1$) for which $\int_{\underline a}^{\bar a} \max[0, z''/z']\,ds$ is finite. Then $(z, U_A)$ with $U_A$ defined by (15), $U_A' = 0$ on $(0, \underline a)$, $m(a) k$ on $(\underline a, \bar a)$, $1$ on $(\bar a, 1)$, maximizes total welfare (12) among all feasible pairs $(z, \check U_A)$: whenever $(z, \check U_A)$ is feasible, $(z, U_A)$ is feasible and has welfare at least that of $(z, \check U_A)$.
--
--   Differences from the source:
--   - reading: a boundary z : [a̲, ā] → [b̲, b̄] → the boundary with the normalization b̄ = 1 bound as a hypothesis; reason: Section 6 assumes b̄ = 1 without loss of generality (p. 21, by exchanging the roles of the goods); ẑ = 1 above ā presupposes it
--   - reading: (z, U_A) maximizes total welfare (12) among all feasible pairs (z, Ǔ_A) → whenever (z, Ǔ_A) is feasible, (z, U_A) is feasible and welfare12(z, U_A) ≥ welfare12(z, Ǔ_A); reason: a maximizer among feasible pairs is itself feasible; if no feasible pair with boundary z exists the claim is empty, as in the source
--   - encoding: m(a) = exp(∫ max[0, z″/z′]) · ∏ … → the integral ∫_{a̲}^{ā} max[0, z″/z′] ds is assumed finite; reason: otherwise m = ∞ on (a̲, ā] and k = 0, so m·k in (15) is undefined; the hypothesis excludes only those undefined cases
--   - reading: ∏ over t ≤ a with z′₊(t) > z′₋(t) → the product over the upward kinks t ∈ (a̲, ā) with t ≤ a; reason: z is defined on [a̲, ā], so z′₊(ā) and z′₋(a̲) are undefined; the kinks are the interior break points
--   - encoding: z′, z″ and U_A′ → derivatives (the values at the finitely many break points are immaterial); reason: z is piecewise C², so its derivatives exist off a finite set
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 4, p. 23

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf
import Definitions.hex_db.hex_9a.Def_ScreeningTollsDamages_FeasiblePair

namespace ScreeningTollsDamages

/-- **Lemma 4** (arXiv:2508.04456v6, Lemma 4, p. 23). Fix a piecewise twice continuously
differentiable boundary `z`. Then `(z, U_A)`, with `U_A` defined by (15), maximizes total welfare
(12) among all feasible pairs `(z, Ǔ_A)`:
`U_A′ = 0` on `(0, a̲)`, `m(a)·k` on `(a̲, ā)`, `1` on `(ā, 1)`, with
`m(a) = exp(∫_{a̲}^a max[0, z″/z′] ds) · ∏_{t ≤ a, z′₊(t) > z′₋(t)} z′₊(t)/z′₋(t)` and
`k = 1 / max{m(ā), m(ā)/z′₋(ā)}`.

**Formalization Note** "Maximizes among all feasible pairs" is stated as: whenever `(z, Ǔ_A)` is
a feasible pair, `(z, U_A)` is a feasible pair and its welfare (12) is at least that of
`(z, Ǔ_A)`. Setting of Section 6: Assumption 1, `s_A, s_B > 0`, `s_A + s_B ≤ 1`, and the
boundary `z : [a̲, ā] → [b̲, 1]` normalized to `b̄ = 1` (p. 21); Assumption 2 is part of feasibility.
`hint` asks the integral in `m` to be finite (otherwise `m = ∞` and (15) is undefined). -/
theorem lemma_4 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (alo ahi : ℝ) (z : ℝ → ℝ) (hz : IsBoundary alo (z alo) ahi 1 z)
    (hz2 : PiecewiseCkOn 2 z alo ahi)
    (hint : IntervalIntegrable (fun s => max 0 (deriv (deriv z) s / deriv z s))
      MeasureTheory.volume alo ahi) :
    ∀ UA' : ℝ → ℝ, FeasiblePair f sA sB alo ahi z UA' →
      FeasiblePair f sA sB alo ahi z (UA15 alo ahi z) ∧
        welfare12 f alo ahi z UA' ≤ welfare12 f alo ahi z (UA15 alo ahi z) := by sorry

end ScreeningTollsDamages
