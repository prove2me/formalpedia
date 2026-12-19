-- Prove2me | Theorems.hex_de.hex_cc.Thm_AutobidInapprox_completeness_approx
-- name    : AutobidInapprox.completeness_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:52:13.536026+00:00
-- url     : https://prove2.me/theorems/decc8667-564e-545d-8a7e-9d3c05178b29
-- title:
--   Revenue and welfare completeness under $\beta$-approximate equilibria (bound (8))
-- statement:
--   This is the completeness half of the reductions behind Theorems 3.10 and 3.14, stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). It corresponds to the revenue lower bound (8) and the welfare lower bound $\mathrm{LWel}\ge(1+\epsilon)|E|+(1-2\epsilon)\sum_e\bigvee_\sigma(m_{e,\sigma}=M)$ of Section 3.2. "High" means a multiplier $\ge(1-\beta)M$.
--
--   Let $L$ be a label-cover instance with left vertices $U$, right vertices $V$, alphabet $\Sigma$, edges $E$ (edge $e$ joins $u_e$ and $v_e$) and projections $\Pi_e$. Let $f_1:U\to\Sigma$ and $f_2:V\to\Sigma$ be a labeling satisfying **every** edge, i.e. $\Pi_e(f_1(u_e))=f_2(v_e)$ for all $e\in E$.
--
--   Consider an autobidding instance with maximum multiplier $M$ that contains:
--
--   1. for every edge $e$, an edge gadget (Tables 4 and 5) with edge autobidder $E_e$, edge item $e$, incumbent item $\iota_e$ and label autobidders $c_{e,\sigma}$;
--   2. label autobidders $\ell_1(u,\sigma)$ and $\ell_2(v,\sigma)$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium. Assume $\epsilon>0$, $\beta\ge0$, $\beta(1+\epsilon)<\epsilon$, $1+\beta<M$ and $\beta+(1+\epsilon)/M<1$. Suppose that:
--
--   1. the labels chosen by $(f_1,f_2)$ are high: $m_{\ell_1(u,f_1(u))}\ge(1-\beta)M$ and $m_{\ell_2(v,f_2(v))}\ge(1-\beta)M$;
--   2. every AND gadget with two high inputs has a high output: if $m_{\ell_1(u_e,\sigma)}$ and $m_{\ell_2(v_e,\Pi_e(\sigma))}$ are high, then so is $m_{c_{e,\sigma}}$.
--
--   Then the edge revenue and the incumbent welfare satisfy
--
--   $$
--   \sum_{e\in E}x_{E_e,e}\,p_e\ \ge\ (1-\beta)|E|,\qquad \sum_{e\in E}\sum_i x_{i,\iota_e}v_{i,\iota_e}\ \ge\ \Big(1-\frac{\epsilon+2\beta}{1-\beta-(1+\epsilon)/M}\Big)|E|,
--   $$
--
--   where $p_e$ is the highest competing bid on the edge item $e$.
--
--   Together with the [revenue soundness](p2m:theorem/5139679b-7885-569e-b6e5-f6ba1f934c67) and [welfare soundness](p2m:theorem/8e692efe-e987-5202-82f9-e66a420cf172) bounds, this gives the revenue and welfare gaps of Theorems 3.10 and 3.14 for approximate equilibria. A satisfiable instance yields revenue about $|E|$ and incumbent welfare about $|E|$, while in a soundness instance both are at most about $\delta_{\mathrm{LC}}|E|$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, revenue bound (8) (p. 15), welfare lower bound after (9) (p. 16), completeness parts of Theorems 3.10 (pp. 28-29) and 3.14; Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Completeness under approximate equilibria** (arXiv:2602.09110v1, revenue bound (8), p. 15,
the welfare lower bound after (9), p. 16, and the completeness part of the proofs of Theorems 3.10
and 3.14; Definition 2.5 and Remark 2.7). Let `L` be a label-cover instance and `(f₁, f₂)` a
labeling satisfying all of its edges. Consider an instance containing one edge gadget per edge, whose
label autobidders `c_{e,σ}` are AND outputs of the label autobidders `ℓ₁(u, σ)`, `ℓ₂(v, σ)`, and a
`β`-approximate equilibrium in which the labels chosen by `(f₁, f₂)` are high (`≥ (1 − β) M`) and
every AND gadget with two high inputs has a high output. Then the edge revenue is at least
`(1 − β)|E|` and the incumbent welfare is at least `(1 − (ε + 2β)/(1 − β − (1 + ε)/M)) |E|`. -/
theorem completeness_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (f₁ : Fin L.a → Fin L.s) (f₂ : Fin L.b → Fin L.s) (hsat : L.numSat f₁ f₂ = L.m)
    (I : Instance N S) (ε β : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hf₁ : ∀ u, (1 - β) * I.M ≤ m (ℓ₁ u (f₁ u)))
    (hf₂ : ∀ v, (1 - β) * I.M ≤ m (ℓ₂ v (f₂ v)))
    (hAND : ∀ e σ, (1 - β) * I.M ≤ m (ℓ₁ (L.edge e).1 σ) →
      (1 - β) * I.M ≤ m (ℓ₂ (L.edge e).2 (L.proj e σ)) → (1 - β) * I.M ≤ m (c e σ)) :
    (1 - β) * L.m ≤
        ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ∧
      (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) * L.m ≤
        ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) := by
  sorry

end AutobidInapprox
