-- Prove2me | Theorems.hex_e7.hex_67.Thm_AutobidInapprox_csp_restrict_seq
-- name    : AutobidInapprox.csp_restrict_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:40:17.281473+00:00
-- url     : https://prove2.me/theorems/e7676275-3078-5e66-b1a5-442fbbb16c4c
-- title:
--   Section 4 reduction: the label part of any sequence is a label-gadget sequence
-- statement:
--   This lemma isolates the label assignment part of a sequence of the Section 4.1 reduction instance. The proof of Theorem 4.5 uses it implicitly when it applies Lemma 4.3 and Corollary 4.4 to the gadgets inside the reduction.
--
--   Consider the reduction instance for a label CSP with variables $z_1,\dots,z_d$, a nonempty label set $\Sigma$ and clauses $\mathcal C$. It has label autobidders $(i,\sigma)$ with gadget items $(i,j)$ (the label assignment gadgets scaled by $\eta$), and clause autobidders $C$ with clause items $C$ (valued $1+\epsilon$ by $C$ and $1/M$ by its active labels). Let $\eta>0$, $K>0$, $\epsilon>0$ and $M\ge1$.
--
--   Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$ be any second-price sequence of this instance that satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then for every round $t\in[T]$:
--
--   1. no clause autobidder receives any part of a gadget item: $x^{(t)}_{C,(i,j)}=0$;
--   2. no label autobidder receives any part of a clause item: $x^{(t)}_{(i,\sigma),C}=0$;
--   3. the restriction $\bigl(m^{(t)}_{(i,\sigma)},\,x^{(t)}_{(i,\sigma),(i',j)}\bigr)$ to the label autobidders and gadget items is a second-price sequence of the $d$ label assignment gadgets side by side that satisfies the same $\beta$-approximate time-average RoS constraints.
--
--   The reason is that every gadget item is valued positively by some label, while clause autobidders bid $0$ on it. Conversely, a clause autobidder bids at least $1+\epsilon$ on its clause item, while the active labels bid at most $M\cdot\frac1M=1$ there. So the two parts of the instance only interact through the clause items' prices.
--
--   This lets the soundness analysis of the label gadgets (Lemma 4.3, Corollary 4.4) be applied verbatim inside the reduction.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1 (pp. 19-20), proof of Theorem 4.5 (p. 32, application of Lemma 4.3 / Corollary 4.4 inside the reduction), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The label part of a Section 4 sequence** (arXiv:2602.09110v1, Section 4.1 and the proof of
Theorem 4.5, p. 32, where Lemma 4.3 / Corollary 4.4 are applied to the label assignment gadgets
inside the reduction instance). Let `η, K, ε > 0`, `M ≥ 1` and `L` nonempty. In every second-price
sequence of `cspInstance` satisfying the `β`-approximate time-average RoS constraints:
* no clause autobidder ever receives a gadget item, and no label autobidder ever receives a clause
  item;
* restricting multipliers and allocations to the label autobidders and the gadget items gives a
  second-price sequence of `labelGadgets d L η M K` satisfying the same constraints. -/
theorem csp_restrict_seq (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
    (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ)
    (hseq : (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) :
    (∀ t ∈ Finset.Icc 1 T, ∀ c q, x t (Sum.inr c) (Sum.inl q) = 0) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ p c, x t (Sum.inl p) (Sum.inr c) = 0) ∧
    (labelGadgets d L η M K).IsSecondPriceSeq T β (fun t p => m t (Sum.inl p))
      (fun t p q => x t (Sum.inl p) (Sum.inl q)) := by
  sorry

end AutobidInapprox
