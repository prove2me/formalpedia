-- Prove2me | Theorems.hex_e2.hex_bd.Thm_Bathtub_exists_max_setLIntegral
-- name    : Bathtub.exists_max_setLIntegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:18:20.728825+00:00
-- url     : https://prove2.me/theorems/e2bd0db3-5d16-5590-b564-c4d909578d5a
-- title:
--   Bathtub principle: existence of an optimal set of mass at most $k$
-- statement:
--   Let $\mu$ be a finite measure on $\mathbb R$ without atoms ($\mu(\{x\})=0$ for every $x$), let $g:\mathbb R\to\mathbb R$ be measurable, let $S\subseteq\mathbb R$ be measurable and let $k\in[0,+\infty]$. Then there is a measurable set $A\subseteq S$ with $\mu(A)\le k$ such that
--
--   $$\int_B g^+\,d\mu\;\le\;\int_A g^+\,d\mu\qquad\text{for every measurable }B\subseteq S\text{ with }\mu(B)\le k,$$
--
--   where $g^+=\max(g,0)$ and the integrals are taken in $[0,+\infty]$.
--
--   This is the existence half of the bathtub principle: a capacity-constrained planner who collects $g^+(x)$ from every item $x$ she includes has an optimal measurable selection. The optimum fills capacity with an upper level set $\{g>t\}$ and, when needed, a part of the tie set $\{g=t\}$ of the right mass, which exists because $\mu$ has no atoms. In the retailer capacity problem it supplies an optimal assortment response of the monopolist at every seller-entry history, on and off the equilibrium path.
-- source:
--   Bathtub principle, Lieb and Loss, Analysis (2nd ed., AMS 2001), Theorem 1.14; needed for the monopolist's capacity allocation at every entry history in Hervas-Drane and Shelegia, Retailer-Led Marketplaces, Management Science (2025), doi:10.1287/mnsc.2023.00315, Appendix A, proof of Proposition 2.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set

namespace Bathtub

/-- Bathtub principle, existence: for a finite atomless measure on `ℝ`, a measurable weight `g`
and a measurable domain `S`, some measurable `a ⊆ S` of mass at most `k` maximizes
`∫_b (g)⁺` among all measurable `b ⊆ S` of mass at most `k`. -/
theorem exists_max_setLIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0)
    (g : ℝ → ℝ) (hg : Measurable g) (S : Set ℝ) (hS : MeasurableSet S) (k : ENNReal) :
    ∃ a ⊆ S, MeasurableSet a ∧ μ a ≤ k ∧
      ∀ b ⊆ S, MeasurableSet b → μ b ≤ k →
        ∫⁻ x in b, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x in a, ENNReal.ofReal (g x) ∂μ := by sorry

end Bathtub
