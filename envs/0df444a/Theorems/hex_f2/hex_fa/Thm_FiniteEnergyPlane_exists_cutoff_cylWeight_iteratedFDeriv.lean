-- Prove2me | Theorems.hex_f2.hex_fa.Thm_FiniteEnergyPlane_exists_cutoff_cylWeight_iteratedFDeriv
-- name    : FiniteEnergyPlane.exists_cutoff_cylWeight_iteratedFDeriv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:15:52.894299+00:00
-- url     : https://prove2.me/theorems/f2fa5e8f-b0c8-5de6-b878-781822166603
-- title:
--   Cutoffs at the punctures of a punctured disk with bounded weighted derivatives of all orders
-- statement:
--   Let $\Gamma_0\subset\mathbb C$ be a finite set and $w(z)=\prod_{p\in\Gamma_0}|z-p|$ the cylindrical weight of the definition `FiniteEnergyPlane_GraphChart`. Write $D$ for the open unit disk and $\mu$ for the measure $w^{-2}\,dA$ on $D$.
--
--   There are functions $\chi_k:\mathbb C\to\mathbb R$, $k\in\mathbb N$, such that
--
--   1. every $\chi_k$ is $C^\infty$ with $0\le\chi_k\le1$;
--   2. every $\chi_k$ vanishes on a neighbourhood of $\Gamma_0$;
--   3. for every $z\notin\Gamma_0$ and all sufficiently large $k$, $\chi_k\equiv1$ on a neighbourhood of $z$;
--   4. for every order $n$,
--   $$\sup_{k}\ \sup_{z\in D}\ w(z)^n\,\|D^n\chi_k(z)\|<\infty .$$
--
--   Role: approximation of maps on the punctured disk by maps vanishing near the punctures in the Sobolev spaces of every order of the cylindrical metric $w^{-2}|dz|^2$. It extends `FiniteEnergyPlane.exists_cutoff_cylWeight` from first derivatives to all orders.
--
--   **Formalization Note** $D$ is `ball (0 : ℂ) 1`, $w$ is `cylWeight Γ₀`, $D^n\chi_k$ is `iteratedFDeriv ℝ n (χ k)`, and item 3 is `∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1`. The position of $\Gamma_0$ is arbitrary.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Cutoffs at the punctures with bounded weighted derivatives of all orders.** For a finite set
`Γ₀ ⊂ ℂ` there are smooth functions `χ k : ℂ → ℝ` (`k : ℕ`) with values in `[0, 1]`, each vanishing on
a neighbourhood of `Γ₀`, such that at every `z ∉ Γ₀` eventually `χ k = 1` near `z`, and such that for
every order `n` the quantity `cylWeight Γ₀ z ^ n * ‖D^n (χ k) z‖` is bounded on the open unit disk
uniformly in `k`. -/
theorem exists_cutoff_cylWeight_iteratedFDeriv (Γ₀ : Finset ℂ) :
    ∃ χ : ℕ → ℂ → ℝ,
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
        cylWeight Γ₀ z ^ n * ‖iteratedFDeriv ℝ n (χ k) z‖ ≤ C := by
  sorry

end FiniteEnergyPlane
