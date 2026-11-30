-- Prove2me | Theorems.hex_e4.hex_6a.Thm_PhyloCSP_deFinetti_contractable
-- name    : PhyloCSP.deFinetti_contractable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:44:44.542071+00:00
-- url     : https://prove2.me/theorems/e46a96d4-6afd-5d2f-958c-3995c9189f27
-- title:
--   de Finetti–Ryll-Nardzewski theorem with an explicit directing measure
-- statement:
--   This is the de Finetti–Ryll-Nardzewski theorem, in a form that names the directing random measure explicitly.
--
--   Let $(\Omega,\mathcal A,P)$ be a probability space, let $\beta$ be a standard Borel space, and let $X_0,X_1,\dots$ be $\beta$-valued random variables. Assume the sequence is *contractable* (spreadable): for every $n$ and every strictly increasing $k_0<k_1<\dots<k_{n-1}$,
--   $$
--   (X_{k_0},\dots,X_{k_{n-1}}) \overset{d}{=} (X_0,\dots,X_{n-1}).
--   $$
--   Then there is a measurable map $\Lambda$ from sequences in $\beta^{\mathbb N}$ to probability measures on $\beta$ such that, writing $\alpha=\Lambda(X_0,X_1,\dots)$:
--
--   1. $\alpha$ is unchanged by any fixed injective reindexing: for every injective $k:\mathbb N\to\mathbb N$, almost surely $\Lambda\bigl((X_{k(i)})_i\bigr)=\alpha$;
--   2. conditionally on $\alpha$, the variables are iid with law $\alpha$: for distinct indices $k_0,\dots,k_{n-1}$, measurable sets $A_0,\dots,A_{n-1}\subseteq\beta$, and a measurable set $W$ of probability measures,
--   $$
--   P\bigl(\alpha\in W,\ X_{k_i}\in A_i\ \forall i\bigr)=\int_{\{\alpha\in W\}}\prod_{i<n}\alpha(A_i)\,dP .
--   $$
--
--   In the paper this is the theorem cited as [dF37, Kal05] (Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Theorem 1.1). It is used in Section 8 for exchangeable families of colors (Theorem 9.5, Lemma 9.6, with Corollary 8.2), and in Lemma 9.6 for the states along a descending chain of branchpoints.
--
--   **Formalization Note** The directing measure is a measurable function of the sequence (the empirical-measure limit). Conditional independence is expressed by the joint-law identity above.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Section 8 and Section 9.3, citing [dF37, Kal05] (Kallenberg, Probabilistic Symmetries and Invariance Principles, Springer 2005, Theorem 1.1)

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

theorem deFinetti_contractable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → β)
    (hX : ∀ i, Measurable (X i))
    (hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => X (k i) ω) = P.map (fun ω (i : Fin n) => X i ω)) :
    ∃ Λ : (ℕ → β) → Measure β, Measurable Λ ∧ (∀ x, IsProbabilityMeasure (Λ x)) ∧
      (∀ k : ℕ → ℕ, Function.Injective k →
        ∀ᵐ ω ∂P, Λ (fun i => X (k i) ω) = Λ (fun i => X i ω)) ∧
      ∀ (n : ℕ) (k : Fin n → ℕ), Function.Injective k →
        ∀ A : Fin n → Set β, (∀ i, MeasurableSet (A i)) →
        ∀ W : Set (Measure β), MeasurableSet W →
          P {ω | Λ (fun i => X i ω) ∈ W ∧ ∀ i, X (k i) ω ∈ A i} =
            ∫⁻ ω in {ω | Λ (fun i => X i ω) ∈ W}, ∏ i, Λ (fun i => X i ω) (A i) ∂P := by sorry

end PhyloCSP
