-- Prove2me | Theorems.hex_ed.hex_4a.Thm_FullHolant_Supplement_lemma_F_9_matching_product_uniqueness
-- name    : FullHolant.Supplement.lemma_F_9_matching_product_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:36.513628+00:00
-- url     : https://prove2.me/theorems/ed4a7310-15a6-53ab-9d64-dd44e1b8f257
-- title:
--   Section F.9 — proportional products of nonsingular anti-diagonal binaries on perfect matchings have the same matching and proportional factors
-- statement:
--   Let $\sigma,\tau$ be perfect matchings of the variables $\{0,\dots,n-1\}$, written as fixed-point-free involutions. Attach to every matched pair $\{u,\sigma(u)\}$, read in the order $u<\sigma(u)$, a nonsingular anti-diagonal binary $B_u$. That is, $B_u(\alpha,\alpha)=0$ and $B_u(\alpha,\bar\alpha)\ne0$. Do the same for $\tau$ with binaries $C_u$. Suppose the two matching products are proportional:
--   $$\prod_{u<\sigma(u)}B_u\bigl(x_u,x_{\sigma(u)}\bigr)=c\prod_{u<\tau(u)}C_u\bigl(x_u,x_{\tau(u)}\bigr)\qquad\text{for all }x\in\{0,1\}^n .$$
--   Then:
--   1. the matchings coincide, $\sigma=\tau$;
--   2. $c\ne0$;
--   3. each factor is a nonzero multiple of the corresponding factor: for every $u<\sigma(u)$ there is $\mu_u\ne0$ with $B_u=\mu_uC_u$.
--
--   This is the uniqueness statement used throughout Section F.9: "Such binary factors are irreducible, so uniqueness of irreducible factorization identifies both their variable pairs and their projective values." It applies to $X$-matching products and to the $\mathcal B_{\mathrm{ARS}}$ products $\bigotimes(0,a,\bar a,0)$ produced by Theorem F.4.13. It is the step that turns comparisons of two contraction orders, as in (F.39), into statements about individual binary factors.
--
--   **Formalization Note.** A matching is a map $\sigma$ with $\sigma(\sigma(u))=u$ and $\sigma(u)\ne u$. The product runs over the representatives $u<\sigma(u)$, one per pair.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Section F.9, opening of the proof of Theorem F.9.1 ('An X-matching product is a nonzero scalar multiple of ⊗_{e∈P} X_e ... Such binary factors are irreducible, so uniqueness of irreducible factorization identifies both their variable pairs and their projective values.'), used in Lemmas F.9.4–F.9.5, p.F-59 (PDF p.77).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_9_matching_product_uniqueness {n : ℕ} (σ τ : Fin n → Fin n)
    (hσ : ∀ u, σ (σ u) = u) (hσ' : ∀ u, σ u ≠ u) (hτ : ∀ u, τ (τ u) = u) (hτ' : ∀ u, τ u ≠ u)
    (B C : Fin n → Bool → Bool → ℂ)
    (hB0 : ∀ u α, B u α α = 0) (hB1 : ∀ u α, B u α (!α) ≠ 0)
    (hC0 : ∀ u α, C u α α = 0) (hC1 : ∀ u α, C u α (!α) ≠ 0) (c : ℂ)
    (hprop : ∀ x : Fin n → Bool,
      ∏ u ∈ univ.filter (fun u => u < σ u), B u (x u) (x (σ u)) =
        c * ∏ u ∈ univ.filter (fun u => u < τ u), C u (x u) (x (τ u))) :
    σ = τ ∧ c ≠ 0 ∧
      ∀ u, u < σ u → ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p q : Bool, B u p q = μ * C u p q := by sorry

end FullHolant.Supplement
