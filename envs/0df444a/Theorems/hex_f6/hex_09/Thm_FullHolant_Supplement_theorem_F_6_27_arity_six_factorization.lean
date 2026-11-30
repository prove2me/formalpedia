-- Prove2me | Theorems.hex_f6.hex_09.Thm_FullHolant_Supplement_theorem_F_6_27_arity_six_factorization
-- name    : FullHolant.Supplement.theorem_F_6_27_arity_six_factorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:53:34.164751+00:00
-- url     : https://prove2.me/theorems/f609daf4-76f2-5fea-80c2-79cf2b464e84
-- title:
--   Theorem F.6.27 (proof) — for $r=3$, singular closures force $\kappa=1$ and factor the arity-six tensor
-- statement:
--   Let $N\ge3$ be odd. Let $F:\{0,1\}^n\to\mathbb C$, and let $E_i=\{L_i,R_i\}$ $(i=1,2,3)$ be equality constraints of $F$:
--   $$F(z)\ne0\ \Longrightarrow\ z_{L_i}=z_{R_i}.$$
--   Suppose $F(z)=h(z_{L_1},z_{L_2},z_{L_3})$ on the equality locus, for a logical tensor $h:\mathbb F_2^3\to\mathbb C$ with the following properties.
--
--   1. $h$ is nowhere zero and $h(000)=1$.
--   2. Every diagonal restriction $h|_{t_i=t_j}$ has tensor rank one.
--   3. For every phase $s\in\mu_N$, the two-bit matrix obtained by closing $E_1$ at phase $s$,
--   $$H_1(s)=\begin{pmatrix}h(000)-s\,h(100)&h(001)-s\,h(101)\\h(010)-s\,h(110)&h(011)-s\,h(111)\end{pmatrix},$$
--   is singular.
--
--   Then there are $\rho_1,\rho_2,\rho_3\ne0$ with
--   $$F(z)=\prod_{i=1}^3B_i(z_{L_i},z_{R_i}),\qquad B_i=\begin{pmatrix}1&0\\0&\rho_i\end{pmatrix}.$$
--
--   In the proof of Theorem F.6.27, this is the arity-six case $r=3$. Lemma F.6.26 puts $h$ in the form (F.29) with a parameter $\kappa$. Each nonzero $E_1$-closure is a binary matching product, so its logical matrix has rank one, which is hypothesis 3. The determinant formula then forces $\kappa=1$. Hence $\tilde f$ is a product of three binaries, contradicting irreducibility.
--
--   **Formalization Note.** The edges are given by index maps $L,R:\mathrm{Fin}\,3\to\mathrm{Fin}\,n$, and the rank-one hypothesis is stated as in the published `lemma_F_6_26`. Hypothesis 3 is the vanishing of the $2\times2$ determinant at every $s$ with $s^N=1$. The proof applies `lemma_F_6_26` (case $r=3$) and `lemma_F_6_27_arity_six_det`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('If r = 3, use Equation (F.29). Let H_i(s) be the two-bit logical coefficient matrix obtained by closing E_i at phase s. For {i, j, k} = [3], det H_i(s) = ρ_jρ_k(κ − 1)(1 − κs²ρ_i²). If κ ≠ 1, the contraction is nonzero and hence rank one for every phase, whereas s ↦ s² permutes the odd-order group μ_N. The last factor cannot vanish at two phases. Thus κ = 1, and the arity-six tensor also factors.'), p.F-50 (PDF p.68); Lemma F.6.26 and Equation (F.29), p.F-49 (PDF p.67).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_arity_six_factorization {n : ℕ} (N : ℕ) (hN : Odd N) (hN3 : 3 ≤ N) (F : (Fin n → Bool) → ℂ)
    (L R : Fin 3 → Fin n) (h : (Fin 3 → Bool) → ℂ)
    (hE : ∀ z, F z ≠ 0 → ∀ i, z (L i) = z (R i))
    (hF : ∀ z, (∀ i, z (L i) = z (R i)) → F z = h (fun i => z (L i)))
    (hnz : ∀ t, h t ≠ 0) (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin 3, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin 3 → Bool → ℂ),
      ∀ t : Fin 3 → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k))
    (hdet : ∀ s : ℂ, s ^ N = 1 →
      (h ![false, false, false] - s * h ![true, false, false]) *
          (h ![false, true, true] - s * h ![true, true, true]) -
        (h ![false, false, true] - s * h ![true, false, true]) *
          (h ![false, true, false] - s * h ![true, true, false]) = 0) :
    ∃ ρ : Fin 3 → ℂ, (∀ i, ρ i ≠ 0) ∧
      ∀ z : Fin n → Bool, F z =
        ∏ i, (if z (L i) = z (R i) then (if z (L i) then ρ i else 1) else 0) := by sorry

end FullHolant.Supplement
