-- Prove2me | Theorems.hex_fe.hex_2a.Thm_FiniteEnergyPlane_exists_contDiff_periodic_log
-- name    : FiniteEnergyPlane.exists_contDiff_periodic_log
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:44:15.64095+00:00
-- url     : https://prove2.me/theorems/fe2a55e4-1d5a-5fae-ab7a-6a9510fb1554
-- title:
--   A smooth periodic logarithm of a smooth loop in $\mathbb{C}\setminus\{0\}$ of winding number zero
-- statement:
--   Let $\psi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ be smooth and $1$-periodic, and suppose there is a continuous $\alpha:\mathbb{R}\to\mathbb{R}$ with
--   $$\psi(t)=|\psi(t)|\,e^{i\alpha(t)}\quad\text{for all } t,\qquad \alpha(1)=\alpha(0).$$
--   Then there is a smooth $1$-periodic $L:\mathbb{R}\to\mathbb{C}$ with
--   $$e^{L(t)}=\psi(t)\qquad\text{for all } t\in\mathbb{R}.$$
--
--   Role: a smooth loop in $\mathbb{C}\setminus\{0\}$ of winding number zero has a smooth periodic logarithm. This is used to normalize boundary loops of real lines.
--
--   **Formalization Note** Smoothness is `ContDiff ℝ ∞`, periodicity is `Function.Periodic _ 1`, and the condition $\alpha(1)=\alpha(0)$ is the winding-zero condition for the continuous angle $\alpha$.
-- source:
--   Standard (smooth lifting of loops in the punctured plane); used for H. Hofer, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace FiniteEnergyPlane

open scoped Real ContDiff

/-- Let `ψ : ℝ → ℂ` be smooth, `1`-periodic and nowhere zero, with `ψ(t) = |ψ(t)| e^{iα(t)}` for a
continuous `α` with `α(1) = α(0)`. Then `ψ = exp ∘ L` for a smooth `1`-periodic `L : ℝ → ℂ`. -/
theorem exists_contDiff_periodic_log (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hper : Function.Periodic ψ 1) (hne : ∀ t, ψ t ≠ 0) (α : ℝ → ℝ) (hα : Continuous α)
    (hpol : ∀ t, ψ t = (‖ψ t‖ : ℂ) * Complex.exp ((α t : ℂ) * Complex.I)) (h01 : α 1 = α 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ Function.Periodic L 1 ∧ ∀ t, Complex.exp (L t) = ψ t := by
  sorry

end FiniteEnergyPlane
