-- Prove2me | Theorems.hex_eb.hex_43.Thm_GradDynFPA_proposition_5_2
-- name    : GradDynFPA.proposition_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:33.586221+00:00
-- url     : https://prove2.me/theorems/eb43824f-ca9f-578e-9b35-19c300082e7e
-- title:
--   Proposition 5.2 (corrected: c^ℓ(b₂) = −1/(2(v₂ − ℓ − 2)) for b₂ > ℓ + 1) — buyer 1's bid ℓ < v₂ − 2 is eliminated in the subgame Γ^ℓ
-- statement:
--   Let $N \ge 2$ buyers have positive integer values $v_1 \ge \dots \ge v_N$ and let $0 \le \ell < v_2 - 2$. In the subgame $\Gamma^\ell$ of Algorithm 1, buyer 1 bids in $B^\ell_1 = \{\ell, \dots, v_1 - 1\}$ and buyer $i \ge 2$ in $B_i$. Let
--   $$\alpha^\ell = \frac{2N(v_1 - \ell - 1)}{v_1 - v_2 + 1},\quad \beta^\ell = \max\Big\{2\alpha^\ell + \frac{8}{v_2 - \ell}, 32\Big\},\quad c^\ell(b_2) = \begin{cases}0 & b_2 \le \ell\\ 1/2 & b_2 = \ell + 1\\ -\frac{1}{2(v_2 - \ell - 2)} & b_2 > \ell + 1,\end{cases}$$
--   let $h^\ell_1 = h_1^{\{\ell\},\ell}$ be (7) on $\Delta(B^\ell_1)$ with $S = \{\ell\}$, and $g^\ell_2 = g_2^{\{0,\dots,\ell\},c^\ell,\ell}$ the cubic potential on $\Delta(B_2)$ with $S = \{0, \dots, \ell\}$. Then buyer 1's bid $\ell$ is eliminated via a potential proof in $\Gamma^\ell$ (Definition 7 with $A'_1 = \{\ell\}$, $A'_i = \emptyset$ for $i \ge 2$) by $h^\ell(x) = \alpha^\ell h^\ell_1(x_1) + \beta^\ell g^\ell_2(x_2)$: it is Lipschitz-differentiable and tangential on $\times_i\Delta(B^\ell_i)$ and $\alpha^\ell\langle \nabla h^\ell_1(x_1), \nabla_1u_1(x)\rangle + \beta^\ell\langle \nabla g^\ell_2(x_2), \nabla_2u_2(x)\rangle \ge x_1(\ell)$ for every $x \in \times_i\Delta(B^\ell_i)$.
--
--   Differences from the source:
--   - correction: cˡ(b₂) = −1/2(v₂ − ℓ − 2) for b₂ > ℓ + 1 → cˡ(b₂) = −1/(2(v₂ − ℓ − 2)); reason: ∑_{b₂} cˡ(b₂) = 0 (required of g, p. 17) forces 1/2 + (v₂ − ℓ − 2)·c = 0; the proof's (19) uses (v₂ − b'₂)/(2(v₂ − ℓ − 2)); read literally, −(v₂ − ℓ − 2)/2 violates ∑c = 0 and condition (3) of Theorem 4.1 for v₂ − ℓ − 2 ≥ 2
--   - reading: "At iteration ℓ < v₂ − 2" of Algorithm 1 → the subgame Γˡ with Bˡ₁ = {ℓ, …, v₁ − 1} and Bˡᵢ = Bᵢ (i ≥ 2), for every ℓ with ℓ + 2 < v₂; reason: the subgames are described in Section 5, p. 19 ("At iteration ℓ ≥ 0, we thus have bid set Bˡ₁ = {ℓ, ℓ + 1, …, v₁ − 1} for buyer 1, and Bˡᵢ = Bᵢ for any i > 1")
--   - encoding: buyers 1, …, N; bids {0, …, vᵢ − 1}; subgame action sets; h^{{ℓ},ℓ}₁ and g^{{0,…,ℓ},cˡ,ℓ}₂ → Fin N with buyer 1 = p1, buyer 2 = p2; bids Fin (v i); subgame actions the subtypes {b // b ∈ S i}; hS and gS on those subtypes; αˡ, βˡ, cˡ named parameters fixed by equations; reason: labelling only
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition 5.2, p. 20 (PDF 20); proof pp. 20–22

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil

/-!
# Proposition 5.2 — eliminating buyer 1's lowest remaining bid `ℓ < v₂ − 2`

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition 5.2, p. 20 (PDF 20); proof pp. 20–22.

Buyers are `Fin N` (buyer 1 is `0`, buyer 2 is `1`). At iteration `ℓ` of Algorithm 1 the subgame
`Γˡ` restricts buyer 1 to the bids `Bˡ₁ = {ℓ, …, v₁ − 1}` and leaves every other buyer's bids
`Bᵢ = {0, …, vᵢ − 1}`; its actions are the subtypes `{b : Fin (v i) // b ∈ S i}`.
-/

namespace GradDynFPA

open Finset

/-- **Proposition 5.2** (arXiv:2606.05108v1, p. 20). Let `N ≥ 2` buyers have positive integer values
`v₁ ≥ ⋯ ≥ v_N` and let `0 ≤ ℓ < v₂ − 2`. In the subgame `Γˡ` (buyer 1 bids in `{ℓ, …, v₁ − 1}`,
buyer `i ≥ 2` in `Bᵢ`), buyer 1's bid `ℓ` is eliminated via a potential proof (Definition 7, with
`A'₁ = {ℓ}` and `A'ᵢ = ∅` for `i ≥ 2`) by `hˡ(x) = αˡ hˡ₁(x₁) + βˡ gˡ₂(x₂)`, where
`hˡ₁ = h₁^{{ℓ},ℓ}` is (7) on `Δ(Bˡ₁)` with `S = {ℓ}`, `gˡ₂ = g₂^{{0,…,ℓ},cˡ,ℓ}` is the cubic potential
on `Δ(B₂)` with `S = {0, …, ℓ}`, and
`αˡ = 2N(v₁ − ℓ − 1)/(v₁ − v₂ + 1)`, `βˡ = max{2αˡ + 8/(v₂ − ℓ), 32}`,
`cˡ(b₂) = 0` for `b₂ ≤ ℓ`, `1/2` for `b₂ = ℓ + 1`, `−1/(2(v₂ − ℓ − 2))` for `b₂ > ℓ + 1`. -/
theorem proposition_5_2 (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1) (l : ℕ) (hl : l + 2 < v p2)
    (S : ∀ i, Finset (Fin (v i)))
    (hSdef : ∀ i, S i = univ.filter (fun b : Fin (v i) => i ≠ p1 ∨ l ≤ b.val))
    (αl βl : ℝ)
    (hα : αl = 2 * (N : ℝ) * ((v p1 : ℝ) - l - 1) /
      ((v p1 : ℝ) - v p2 + 1))
    (hβ : βl = max (2 * αl + 8 / ((v p2 : ℝ) - l)) 32)
    (cl : {b : Fin (v p2) // b ∈ S p2} → ℝ)
    (hc : ∀ b, cl b = if b.1.val ≤ l then 0 else if b.1.val = l + 1 then 1 / 2
      else -1 / (2 * ((v p2 : ℝ) - l - 2))) :
    EliminatesViaPotential (subUtil (fpaUtil v) S)
      (fun i => univ.filter (fun b : {b : Fin (v i) // b ∈ S i} => i = p1 ∧ b.1.val = l))
      (fun y => αl * hS (univ.filter (fun b : {b : Fin (v p1) // b ∈ S p1} => b.1.val = l))
          (y p1) +
        βl * gS (univ.filter (fun b : {b : Fin (v p2) // b ∈ S p2} => b.1.val ≤ l)) cl
          (y p2)) := by sorry

end GradDynFPA
