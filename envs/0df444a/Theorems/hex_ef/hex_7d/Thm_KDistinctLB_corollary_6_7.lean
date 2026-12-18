-- Prove2me | Theorems.hex_ef.hex_7d.Thm_KDistinctLB_corollary_6_7
-- name    : KDistinctLB.corollary_6_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:14.810898+00:00
-- url     : https://prove2.me/theorems/ef7dcf59-57e6-5471-b993-d7beaaaa23e0
-- title:
--   Corollary 6.7 — $\|\Psi^\partial_{\ell+1}\psi\|\le O(1/\sqrt n)\|\Upsilon^+_\ell\psi\|$
-- statement:
--   Fix $k\ge2$ and $c_0>0$. There is $C$ such that for the collections $M_\ell$ of Section 6.1, every $\ell\in[k-1]$ and every $\psi\in\mathcal X\otimes\mathcal A$,
--   $$\|\Psi^\partial_{\ell+1}\psi\|\le\frac C{\sqrt n}\,\|\Upsilon^+_\ell\psi\| .$$
--
--   Differences from the source:
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: μ_k contains exactly one k-block, all other blocks are smaller, and Ω(n) ℓ-blocks for all ℓ ∈ [k−1] → IsKDistBase k c₀ h: the highlighted block of h is a k-block, every other block has size < k, and there are at least c₀ n blocks of size ℓ for every ℓ ∈ [k−1]; reason: Ω(n) read as an explicit constant c₀ > 0 quantified before n
--   - encoding: M_k: the orbit of μ_k with L⁺_μ the supersets of its only k-block → the orbit of the highlighted partition (μ_k, k-block) with L⁺_μ the supersets of the highlighted block; reason: p. 35: for M_k there is no difference between the highlighted and unhighlighted versions
--   - encoding: μ_ℓ obtained from μ_{ℓ+1} by splitting off one element of its highlighted block → hier: split off the largest element of the highlighted block at each step; reason: the orbit M_ℓ does not depend on which element is split off
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 37, Corollary 6.7

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Corollary 6.7** (arXiv:2604.05133v2, p. 37). For `k ≥ 2` and `c₀ > 0` there is `C` such that
for the collections `M_ℓ` of Section 6.1, every `ℓ ∈ [k−1]` and every `ψ ∈ X ⊗ A`:
`‖Ψ^∂_{ℓ+1}ψ‖ ≤ (C/√n) ‖Υ⁺_ℓψ‖`. -/
theorem corollary_6_7 :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)),
        ‖app ((hlUniform (q := q) (Mcoll h k (ℓ + 1))).psiDel (W := W)
            (hlKS (Mcoll h k (ℓ + 1)))) ψ‖ ≤
          C / Real.sqrt n *
            ‖app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ‖ := by sorry

end KDistinctLB
