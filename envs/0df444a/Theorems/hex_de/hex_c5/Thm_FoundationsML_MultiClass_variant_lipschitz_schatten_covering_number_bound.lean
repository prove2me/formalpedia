-- Prove2me | Theorems.hex_de.hex_c5.Thm_FoundationsML_MultiClass_variant_lipschitz_schatten_covering_number_bound
-- name    : FoundationsML.MultiClass.variant_lipschitz_schatten_covering_number_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:39.185324+00:00
-- url     : https://prove2.me/theorems/dec5d60e-ff5d-5fef-bd39-8ac3cb6630ea
-- title:
--   (29b) for Definition-2 losses, Schatten-$p$: $A_{S_p}\le\frac{27(L_1\sqrt c+L_2)\Lambda\max_i\|x_i\|_2\kappa_p}{\sqrt n}(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$
-- statement:
--   This is the Schatten-norm version of the covering-number bound (29b) of Lei, Dogan, Zhou and Kloft for losses that are only known to be Lipschitz with respect to the paper's variant of the $\ell_2$-norm (Definition 2), as used in the comparison of Section 4.5. It is Corollary 10 with the $\ell_\infty$-Lipschitz constant $L=L_1\sqrt c+L_2$, stated under explicit measurability hypotheses with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $n,c,d\ge1$, $p\ge1$, $\Lambda>0$, let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$, and let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Let $L_1,L_2\ge0$ with $L_1+L_2>0$, and let $\Psi_y:\mathbb R^c\to\mathbb R$ satisfy
--   $$
--   |\Psi_y(u)-\Psi_y(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y|\qquad(u,v\in\mathbb R^c,\ y\le c).
--   $$
--   Put $L=L_1\sqrt c+L_2$. Identify $w=(w_1,\dots,w_c)$ with the matrix $W\in\mathbb R^{d\times c}$ with columns $w_j$ and consider $H_{S_p,\Lambda}=\{h_W(x)=(\langle w_j,x\rangle)_j:\|W\|_{S_p}\le\Lambda\}$, $\|W\|_{S_p}=(\sum_k\lambda_k(W^\top W)^{p/2})^{1/p}$, with losses $\Psi_y(h(x))\in[0,B_\Psi]$, $B_\Psi>0$. Let $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_{S_p})$ be the worst-case Rademacher complexity of Proposition 8. Assume the measurability of the losses and of the three suprema, as in Corollary 10, together with the conditions of Theorem 6 for this $L$:
--   $$
--   \hat B_\Psi\le2e\,\Lambda B(S)\,ncL,\qquad\log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)ncL}{\epsilon}\quad(\epsilon>4LR(S)),
--   $$
--   with finite $(\epsilon,\ell_\infty)$-covers of the projected loss class for those $\epsilon$. Then, for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{S_p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{27\,(L_1\sqrt c+L_2)\,\Lambda B(S)}{\sqrt n}\,\kappa_p\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big),
--   $$
--   where $\kappa_p=1$ for $p\le2$ and $\kappa_p=\min\{c,d\}^{1/2-1/p}$ for $p>2$.
--
--   Compared with the Gaussian-complexity bound (29a), whose dominant term is $L_1c\,G_{\tilde S}(\tilde H)$, a loss whose only available $\ell_\infty$-constant is $L_1\sqrt c+L_2$ gains nothing beyond logarithmic factors from this route. The covering-number approach improves on (29a) by a factor $\sqrt c$ only when the loss has an $\ell_\infty$-constant of the same order as $L_1$, as in Examples 1 and 2. This is the trade-off described in Section 4.5.
--
--   **Formalization Note** $\lambda_k(W^\top W)$ are the eigenvalues of the Hermitian matrix $W^\top W$. The hypotheses are those of the platform theorem `schatten_norm_covering_number_data_dependent_bound_measurable` (Corollary 10) with $L=L_1\sqrt c+L_2$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.5, eq. (29b) and the discussion on p. 19 (||t||_2 <= sqrt(c)||t||_inf), via Corollary 10, p. 13, and Definition 2, p. 9

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset Matrix
theorem variant_lipschitz_schatten_covering_number_bound {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL12 : 0 < L1 + L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set ((Fin d → ℝ) → Fin c → ℝ) :=
      {h | ∃ W : Matrix (Fin d) (Fin c) ℝ, sch W ≤ Λ ∧ h = fun x j => ∑ r, W r j * x r}
    let B : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2))
    let R : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : (Fin d → ℝ) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : (Fin d → ℝ) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → (Fin d → ℝ) × Fin c) × (Fin n → (Fin d → ℝ) × Fin c) =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2)) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (L1 * Real.sqrt c + L2) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * (L1 * Real.sqrt c + L2) * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
