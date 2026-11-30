-- Prove2me | Theorems.hex_f3.hex_e8.Thm_QuantumOnePCA369_PauliPCA_lemma43_zeroth_layer_assembly
-- name    : QuantumOnePCA369.PauliPCA.lemma43_zeroth_layer_assembly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:21.020028+00:00
-- url     : https://prove2.me/theorems/f3e88aa5-5447-56bc-966a-a03da4172230
-- title:
--   Lemma 4.3: zeroth-layer assembly $\frac{\lambda}{\Delta}a+\frac{\|\xi_\emptyset\|^2}{\Delta^2}\lesssim\frac{np}{\Delta}+\frac{n\eta}{\Delta k}+\frac{k}{\Delta}\sum$
-- statement:
--   Let $C\ge1$, $\lambda,\Delta,k>0$, $p,\eta\ge0$, $n\in\mathbb N$ with $k\ge n$ and $k\ge1/\Delta$, and let $\Sigma\ge0$, $a$, $e$ be real numbers with
--
--   $$a\le Ce^{Cn/k}\Big(\frac{np}{\lambda}+\frac{n\eta}{\lambda k}+\frac{k}{\lambda}\Sigma\Big).$$
--
--   Then
--
--   $$\frac{\lambda}{\Delta}a+\frac{e^2}{\Delta^2}\le Ce^{C}\Big(\frac{np}{\Delta}+\frac{n\eta}{\Delta k}+\frac{k}{\Delta}\big(\Sigma+e^2\big)\Big).$$
--
--   This is the zeroth-layer assembly in the proof of Lemma 4.3. There $a=\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2$ is the residual after all pruning layers, bounded by the induction over layers; $\Sigma=\sum_{\ell=1}^{\ell_0-1}\sum_{s}\|\xi_s\|_\infty^2/\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$ is the normalized noise of layers $\ell\ge1$; and $e=\|\xi_\emptyset\|_\infty$ is the zeroth-layer error. Since $\mathrm{tr}\,\rho=1$, the term $e^2$ is exactly the $\ell=0$ summand, so the right-hand side is the paper's bound with the sum starting at $\ell=0$. The hypotheses $k\ge n$ and $k\ge1/\Delta$ are what the paper uses to absorb $e^{cn/k}\le e^c$ and $\|\xi_\emptyset\|^2/\Delta^2\le(k/\Delta)\|\xi_\emptyset\|^2$.
--
--   **Formalization Note** The absolute constant $c$ of the paper is the parameter $C\ge1$; the lemma is pure real arithmetic.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "So by Lemma 4.1, $1-|\langle\psi|\hat\psi\rangle|^2\lesssim\frac{\lambda}{\Delta}\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2+\frac{\|\xi_\emptyset\|_\infty^2}{\Delta^2}\lesssim e^{cn/k}\Big(\frac{np}{\Delta}+\frac{n\eta}{\Delta k}+\frac{k}{\Delta}\sum_{\ell=0}^{\ell_0-1}\sum_{s}\frac{\|\xi_s\|_\infty^2}{\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)}\Big)\lesssim\frac{np}{\Delta}+\frac{n\eta}{\Delta k}+\frac{k}{\Delta}\sum\dots$ In the second and third lines, we used $k\ge1/\Delta\vee n$", using the previous display $\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2\le ce^{cn/k}\big(\frac{np}{\lambda}+\frac{n\eta}{\lambda k}+\frac{k}{\lambda}\sum_{\ell=1}^{\ell_0-1}\sum_s\dots\big)$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lemma43_zeroth_layer_assembly :
    ∀ (n : ℕ) (C k lam Δ a p η S e : ℝ), 1 ≤ C → 0 < k → (n : ℝ) ≤ k → 1 / Δ ≤ k → 0 < lam → 0 < Δ → 0 ≤ p → 0 ≤ η → 0 ≤ S → a ≤ C * Real.exp (C * n / k) * (n * p / lam + n * η / (lam * k) + k / lam * S) → lam / Δ * a + e ^ 2 / Δ ^ 2 ≤ C * Real.exp C * (n * p / Δ + n * η / (Δ * k) + k / Δ * (S + e ^ 2)) := by sorry

end QuantumOnePCA369.PauliPCA
