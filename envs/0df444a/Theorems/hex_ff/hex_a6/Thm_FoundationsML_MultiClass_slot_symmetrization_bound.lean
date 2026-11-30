-- Prove2me | Theorems.hex_ff.hex_a6.Thm_FoundationsML_MultiClass_slot_symmetrization_bound
-- name    : FoundationsML.MultiClass.slot_symmetrization_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:28.812717+00:00
-- url     : https://prove2.me/theorems/ffa68d9e-a3ce-4edc-8575-ee23f925888b
-- title:
--   Symmetrization and McDiarmid bound for a slot-indexed loss family (Theorem 3.3 scheme)
-- statement:
--   Let $D$ be a probability measure on $X$, $m\ge1$, and let $\Theta$ be a nonempty parameter set. Each parameter $p$ carries losses $\ell_p(s,\cdot):X\to[0,1]$ indexed by the $2m$ slots $s\in\{\mathrm{inl}\,1,\dots,\mathrm{inl}\,m,\mathrm{inr}\,1,\dots,\mathrm{inr}\,m\}$ (measurable in $x$) and a number $e(p)$. Assume:
--
--   1. (ghost) for every $p\in\Theta$ there is $q\in\Theta$ with the same $\mathrm{inl}$-losses and $e(p)\le\mathbb E_{x\sim D}[\ell_q(\mathrm{inr}\,i,x)]$ for every $i$;
--   2. (swap) for every sign pattern $\tau\in\{0,1\}^m$ and $p\in\Theta$ there is $q\in\Theta$ whose losses are those of $p$ with the slots $\mathrm{inl}\,i$ and $\mathrm{inr}\,i$ exchanged exactly for the $i$ with $\tau_i=0$;
--   3. (separability) a countable $\Theta_0\subseteq\Theta$ approximates every $p\in\Theta$ uniformly in all losses and in $e$;
--   4. (complexity) for every sample $S$ and for each side $\mathrm{inl}$/$\mathrm{inr}$, the Rademacher average $\mathbb E_\sigma\sup_{p\in\Theta}\frac1m\sum_i\sigma_i\ell_p(\mathrm{side}\,i,x_i)$ is at most $B$.
--
--   Let $\mathrm{dev}(S)=\sup_{p\in\Theta}\big(e(p)-\frac1m\sum_{i=1}^m\ell_p(\mathrm{inl}\,i,x_i)\big)$. Then $\mathrm{dev}$ is measurable and, for every $\delta\in(0,1)$,
--
--   $$
--   D^{\otimes m}\Big\{S:\ \mathrm{dev}(S)\le 2B+\sqrt{\tfrac{\log(1/\delta)}{2m}}\Big\}\;\ge\;1-\delta .
--   $$
--
--   This is the probabilistic engine of Theorem 3.3 (McDiarmid's inequality plus symmetrization with a ghost sample), in a form where each sample position may carry its own slot-dependent loss. With a single slot it is exactly the proof of Theorem 3.3; the slot structure is what the kernel margin bound (Corollary 9.4) needs, because there the empirical losses at different sample points use different auxiliary coordinates.
--
--   **Formalization Note** Rademacher signs are encoded by `Bool`; suprema are real `sSup` over images of $\Theta$, which are bounded by the $[0,1]$ range of the losses.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 3.3 and its proof, pp. 31-33 (PDF pp. 48-50), as invoked in the proofs of Theorem 9.2 and Corollary 9.4 (Chapter 9, pp. 217-220).

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem slot_symmetrization_bound {X P : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (h1 : ∀ p ∈ Θ, ∃ q ∈ Θ, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D)
    (h2 : ∀ τ : Fin m → Bool, ∀ p ∈ Θ, ∃ q ∈ Θ, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (Θ0 : Set P) (hΘ0 : Θ0.Countable) (hΘ0s : Θ0 ⊆ Θ)
    (h3 : ∀ p ∈ Θ, ∀ ε > 0, ∃ q ∈ Θ0, (∀ s x, |ℓ q s x - ℓ p s x| ≤ ε) ∧ |e q - e p| ≤ ε)
    (B : ℝ)
    (hBl : ∀ S : Fin m → X, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ) ≤ B)
    (hBr : ∀ S : Fin m → X, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ) ≤ B)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Measurable (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)) ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
        ≤ 2 * B + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
