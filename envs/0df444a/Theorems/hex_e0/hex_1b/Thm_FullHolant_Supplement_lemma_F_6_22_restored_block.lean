-- Prove2me | Theorems.hex_e0.hex_1b.Thm_FullHolant_Supplement_lemma_F_6_22_restored_block
-- name    : FullHolant.Supplement.lemma_F_6_22_restored_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:15.576639+00:00
-- url     : https://prove2.me/theorems/e01bee6f-33f6-560c-bed2-2f0a2a1bb945
-- title:
--   Lemma F.6.22 (restoring $i,j$) — the phase-pencil relation yields a binary block or a quaternary CP block
-- statement:
--   This is the step "restoring the variables $i,j$" in the proof of Lemma F.6.22 (A binary factor from contractions).
--
--   Let $N$ be a natural number and write $\mu_N$ for the $N$-th roots of unity. Consider a tensor $T(x_i,x_j,x_k,x_l)$ on four Boolean variables supported on $x_i\oplus x_j=\xi$, so that it is determined by its two slices
--   $$A=T(0,\xi,\cdot,\cdot)=a\,\delta_e+c\,\delta_{\bar e},\qquad B=T(1,\bar\xi,\cdot,\cdot)=b\,\delta_e+d\,\delta_{\bar e},$$
--   on the external pair $(k,l)$, where $e\in\mathbb F_2^2$ and $\bar e$ is its complement. Assume both slices are nonzero, and that the relation $R_N(a,b,c,d)$ of Lemma F.6.13 holds: for some $\alpha\in\mu_N$,
--   $$c=-\alpha a,\ d=-\alpha b;\qquad\text{or}\qquad b=c=0,\ d=\alpha a;\qquad\text{or}\qquad a=d=0,\ c=\alpha b .$$
--   Then:
--
--   1. **Proportional alternative.** $T$ factors as a binary block on $\{i,j\}$ times a binary on $\{k,l\}$:
--   $$T(x_i,x_j,x_k,x_l)=f(x_i,x_j)\,g(x_k,x_l),\qquad g=\delta_e-\alpha\,\delta_{\bar e}.$$
--   Here $f$ is supported on $x_i\oplus x_j=\xi$ and both of its coefficients $f(0,\xi)$ and $f(1,\bar\xi)$ are nonzero.
--   2. **Monomial alternatives.** $T$ is a single quaternary complementary-pair block containing $i,j$: for some string $z=(p_0,p_0\oplus\xi,k_0,l_0)$ and nonzero $\lambda,\mu$,
--   $$T=\lambda\,\delta_z+\mu\,\delta_{\bar z}.$$
--
--   In the proof of Lemma F.6.22, Proposition F.6.21 writes each nonzero restriction pencil as $H\otimes h_s$ with $h_s=(a-sb)\delta_e+(c-sd)\delta_{\bar e}$. Lemma F.6.13 then gives $R_N(a,b,c,d)$, and this lemma turns the pencil back into a factorization of the restriction, with all other blocks nonsingular binaries.
--
--   **Formalization Note.** The tensor is a function of four Booleans `T p q k l` (bit $0$ is `false`). The slices are given by the hypotheses `hA` and `hB`; that they are nonzero is stated as $a\ne0\lor c\ne0$ and $b\ne0\lor d\ne0$. In the CP case the support string has second bit $p_0\oplus\xi$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.22 ('h_s = (a - s b) delta_e + (c - s d) delta_ebar on one external pair ... Every nonzero h_s has ratio in -mu_N, so Lemma F.6.13 applies. Restoring the variables i,j, its proportional alternative gives a binary block {i,j}. Either monomial alternative gives one quaternary CP block containing i,j. ... Both slices A,B are nonzero, so the restored block has both coefficients nonzero.'), p.F-45 (PDF p.63); relation R_N, Equations (F.18)-(F.20), p.F-37.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_22_restored_block (N : ℕ) (T : Bool → Bool → Bool → Bool → ℂ) (ξ e₁ e₂ : Bool) (a b c d : ℂ)
    (hsupp : ∀ p q k l, (p ^^ q) ≠ ξ → T p q k l = 0)
    (hA : ∀ k l, T false ξ k l =
      a * (if k = e₁ ∧ l = e₂ then 1 else 0) + c * (if k = !e₁ ∧ l = !e₂ then 1 else 0))
    (hB : ∀ k l, T true (!ξ) k l =
      b * (if k = e₁ ∧ l = e₂ then 1 else 0) + d * (if k = !e₁ ∧ l = !e₂ then 1 else 0))
    (hAne : a ≠ 0 ∨ c ≠ 0) (hBne : b ≠ 0 ∨ d ≠ 0)
    (hR : ∃ α : ℂ, α ^ N = 1 ∧
      ((c = -α * a ∧ d = -α * b) ∨ (b = 0 ∧ c = 0 ∧ d = α * a) ∨ (a = 0 ∧ d = 0 ∧ c = α * b))) :
    (∃ (f g : Bool → Bool → ℂ) (α : ℂ), α ^ N = 1 ∧
      f false ξ ≠ 0 ∧ f true (!ξ) ≠ 0 ∧ (∀ p q, (p ^^ q) ≠ ξ → f p q = 0) ∧
      (∀ k l, g k l = (if k = e₁ ∧ l = e₂ then 1 else 0) - α * (if k = !e₁ ∧ l = !e₂ then 1 else 0)) ∧
      ∀ p q k l, T p q k l = f p q * g k l) ∨
    (∃ (p₀ k₀ l₀ : Bool) (lam mu : ℂ), lam ≠ 0 ∧ mu ≠ 0 ∧ ∀ p q k l, T p q k l =
      lam * (if p = p₀ ∧ q = (p₀ ^^ ξ) ∧ k = k₀ ∧ l = l₀ then 1 else 0) +
        mu * (if p = !p₀ ∧ q = !(p₀ ^^ ξ) ∧ k = !k₀ ∧ l = !l₀ then 1 else 0)) := by sorry

end FullHolant.Supplement
