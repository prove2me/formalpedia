-- Prove2me | Theorems.hex_e3.hex_4a.Thm_AutobidInapprox_label_gadget_half_active_sequence
-- name    : AutobidInapprox.label_gadget_half_active_sequence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:59:08.901235+00:00
-- url     : https://prove2.me/theorems/e34aa4de-c61c-571e-86bb-a8f04c243606
-- title:
--   Half-activating a single label: any multiplier $s\in[1,M]$ gives a valid exact-RoS sequence
-- statement:
--   This theorem makes concrete the remark after Corollary 4.4: "Lemma 4.3 makes allowance for ... ii) half-activating a single label, in the sense that its multiplier will be much larger than 1, but still far from $M$."
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$.
--
--   **Statement.** Let $n\ge2$, $\eta>0$, $K\ge0$, $T\ge1$, let $\sigma_0\in\Sigma$, and let $1\le s\le M$. Consider the following allocation at every round:
--
--   - label $\sigma_0$ has multiplier $s$ and wins its own item and the shared item;
--   - every other label has multiplier $1$ and wins its own item.
--
--   The resulting constant sequence is a second-price sequence satisfying the time-average RoS constraints of Definition 4.1 with $\beta=0$. Its revenue and welfare are
--   $$
--   \frac1T\sum_{t=1}^T \mathrm{Revenue}(m^{(t)}) = \eta\big(K+1+(n-1)s\big),
--   \qquad
--   \frac1T\sum_{t=1}^T \mathrm{LWel}(x^{(t)}) = \eta\,(nM+K).
--   $$
--
--   So any multiplier $s\in[1,M]$ for a single label is compatible with Definition 4.1, which imposes no maximal-pacing condition. The second highest multiplier stays $1$, so every round lies in $\mathcal T_{\mathrm{sound}}$ of Lemma 4.3. As the source puts it, the analysis accounts for such cases "because they lead to strictly inferior revenue or welfare".
--
--   **Formalization Note** The gadget is `labelGadget L η M K` with the shared item `none`. The sequence is constant in $t$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, remark after Corollary 4.4 (p. 20), Lemma 4.3 (pp. 19-20), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Half-activating a single label** (arXiv:2602.09110v1, remark after Corollary 4.4, p. 20:
"Lemma 4.3 makes allowance for ... ii) half-activating a single label, in the sense that its
multiplier will be much larger than 1, but still far from `M`"). In the label assignment gadget
with `n = |Σ| ≥ 2` labels, for any `s ∈ [1, M]`, the constant sequence in which label `σ₀` has
multiplier `s`, every other label has multiplier `1`, `σ₀` wins its own item and the shared item and
every other label wins its own item, satisfies Definition 4.1 with `β = 0` for every `T ≥ 1`. Its
revenue is `η(K + 1 + (n − 1)s)` and its welfare is `η(nM + K)`. -/
theorem label_gadget_half_active_sequence (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (σ₀ : L) (η M K s : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (hs1 : 1 ≤ s) (hsM : s ≤ M)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : L → ℝ) (x : L → Option L → ℝ),
      m σ₀ = s ∧ (∀ σ, σ ≠ σ₀ → m σ = 1) ∧ x σ₀ none = 1 ∧
      (labelGadget L η M K).IsSecondPriceSeq T 0 (fun _ => m) (fun _ => x) ∧
      (labelGadget L η M K).seqRevenue T (fun _ => m) (fun _ => x) =
        η * (K + 1 + ((Fintype.card L : ℝ) - 1) * s) ∧
      (labelGadget L η M K).seqWelfare T (fun _ => x) =
        η * ((Fintype.card L : ℝ) * M + K) := by
  sorry

end AutobidInapprox
