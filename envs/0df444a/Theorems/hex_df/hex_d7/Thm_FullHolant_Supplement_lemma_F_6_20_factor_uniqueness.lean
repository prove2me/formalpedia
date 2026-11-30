-- Prove2me | Theorems.hex_df.hex_d7.Thm_FullHolant_Supplement_lemma_F_6_20_factor_uniqueness
-- name    : FullHolant.Supplement.lemma_F_6_20_factor_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:50:38.929131+00:00
-- url     : https://prove2.me/theorems/dfd72fc0-d67e-5cd3-adf8-f57ab7508299
-- title:
--   Lemma F.6.20 (proof) — proportional products of binaries on the same disjoint pairs have proportional factors
-- statement:
--   Let $\{(L_k,R_k)\}_{k=1}^d$ be pairwise disjoint oriented pairs of variables, and let $B_k,B'_k$ be binary signatures. Suppose the two products are proportional,
--   $$\prod_{k=1}^dB_k(x_{L_k},x_{R_k})=c\prod_{k=1}^dB'_k(x_{L_k},x_{R_k})\qquad\text{for all }x,$$
--   for some constant $c$, and that the left side is nonzero at some string $x^{(0)}$. Then every factor of the first product is a nonzero multiple of the corresponding factor of the second: for each $k$ there is $\mu_k\ne0$ with
--   $$B_k(p,q)=\mu_k\,B'_k(p,q)\qquad(p,q\in\{0,1\}).$$
--
--   In the proof of Lemma F.6.20, two of the three matching products on the line are proportional on the full remaining matching coset after four variables are fixed. This lemma identifies their binary factors on the common pairs up to nonzero scalars, which gives the common factors asserted by the lemma. It is the uniqueness of tensor factors on disjoint pairs.
--
--   **Formalization Note.** The pairs are given by index maps $L,R:\mathrm{Fin}\,d\to\mathrm{Fin}\,n$ whose $2d$ values are pairwise distinct (injectivity of `Sum.elim L R`); they need not cover all variables. The scalar $c$ is arbitrary, and its nonvanishing follows from the hypotheses.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('Finally, on each pairwise intersection only two tensors contribute to the dependence. Fixing one assignment to four variables with nonzero coefficient leaves the full remaining matching coset, on which their products are proportional. Uniqueness of the factors on disjoint pairs gives the asserted common factors.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_20_factor_uniqueness {n d : ℕ} (L R : Fin d → Fin n) (hinj : Function.Injective (Sum.elim L R))
    (B B' : Fin d → Bool → Bool → ℂ) (c : ℂ)
    (hprop : ∀ x : Fin n → Bool,
      ∏ k, B k (x (L k)) (x (R k)) = c * ∏ k, B' k (x (L k)) (x (R k)))
    (hnz : ∃ x₀ : Fin n → Bool, ∏ k, B k (x₀ (L k)) (x₀ (R k)) ≠ 0) :
    ∀ k, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p q : Bool, B k p q = μ * B' k p q := by sorry

end FullHolant.Supplement
