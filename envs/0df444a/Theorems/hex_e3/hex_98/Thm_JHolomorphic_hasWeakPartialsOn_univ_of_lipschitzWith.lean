-- Prove2me | Theorems.hex_e3.hex_98.Thm_JHolomorphic_hasWeakPartialsOn_univ_of_lipschitzWith
-- name    : JHolomorphic.hasWeakPartialsOn_univ_of_lipschitzWith
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:20:51.100438+00:00
-- url     : https://prove2.me/theorems/e398c146-5f68-4ee2-9de6-26a6ade6451a
-- title:
--   Lipschitz functions on the plane have their pointwise partials as weak partials
-- statement:
--   Let $f:\mathbb{C}\to\mathbb{R}$ be globally Lipschitz. Then the pointwise partial derivatives $\partial_s f(z)=Df(z)\,1$ and $\partial_t f(z)=Df(z)\,i$ (defined as $0$ where $f$ is not differentiable) are weak partial derivatives of $f$ on all of $\mathbb{C}$: for every real $C^\infty$ function $\varphi$ with compact support,
--   $$\int (\partial_s\varphi)\,f = -\int \varphi\,\partial_s f,\qquad \int (\partial_t\varphi)\,f = -\int \varphi\,\partial_t f.$$
--
--   This places Lipschitz functions in the weak-derivative calculus `HasWeakPartialsOn`, so Lipschitz coefficients (for instance reflections of pseudoholomorphic maps across a boundary curve) can be fed into weak product rules and weak Cauchy–Riemann arguments.
--
--   **Formalization Note** The partials are `fderiv ℝ f z 1` and `fderiv ℝ f z Complex.I`, with Mathlib's convention that `fderiv` is `0` at points of non-differentiability. `HasWeakPartialsOn Set.univ` tests against real `C^∞` functions with compact support.
-- source:
--   Standard (Rademacher's theorem and Sobolev spaces); see L. C. Evans, R. F. Gariepy, Measure Theory and Fine Properties of Functions, Section 4.2.3 and Theorem 6.2.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped NNReal

/-- A globally Lipschitz real function on `ℂ` has its pointwise partial derivatives
`fderiv ℝ f z 1`, `fderiv ℝ f z i` as weak partial derivatives on `ℂ`. -/
theorem hasWeakPartialsOn_univ_of_lipschitzWith {f : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasWeakPartialsOn Set.univ f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) := by
  sorry

end JHolomorphic
