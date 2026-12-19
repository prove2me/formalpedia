-- Prove2me | Theorems.hex_f5.hex_15.Thm_AutobidInapprox_lemma_3_6_signal_tie
-- name    : AutobidInapprox.lemma_3_6_signal_tie
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:55:47.014169+00:00
-- url     : https://prove2.me/theorems/f5151cba-044d-51df-8f25-a52219306dae
-- title:
--   Lemma 3.6 fails under signals equal to values
-- statement:
--   Section C (p. 37) of the paper states that under reserve prices set to $\gamma$-approximate signals (Definition 3.16), "Lemma 3.6 is essentially the same". This theorem shows that the claim fails when a signal may equal the value, which Definition 3.16 allows since $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$.
--
--   Consider the label assignment gadget (5) with two labels, scale $\eta>0$, multiplier cap $M>1$ and $K>0$. Its values are
--
--   $$
--   v_{\sigma,\sigma}=\eta M,\qquad v_{\sigma,\sigma'}=\eta\ (\sigma\ne\sigma'),\qquad v_{\sigma,\perp}=\eta K .
--   $$
--
--   Set every signal equal to the value, $\mathrm{sig}_{ij}=v_{ij}$. These are $\gamma$-approximate signals for every $\gamma\le1$. Then for every $\mu\in[1,M)$ the multiplier profile $(m_1,m_2)=(\mu,1)$ is part of an autobidding equilibrium. In that equilibrium the first autobidder wins its own item and the item $\perp$, the second autobidder wins its own item, and each pays exactly its value.
--
--   Now suppose
--
--   $$
--   \frac{2M+K}{2+K}<\mu<M .
--   $$
--
--   Then this equilibrium satisfies neither alternative of Lemma 3.6:
--
--   1. the maximum multiplier exceeds $(M|L|+K)/(|L|+K)$ with $|L|=2$; and
--   2. no multiplier equals $M$.
--
--   Such $\mu$ exist because $K<KM$. The extension of Lemma 3.6 to approximate signals therefore needs an extra hypothesis, for example that each autobidder's signal for its own label item is strictly below its value.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section C (p. 37: 'Lemma 3.6 is essentially the same'), Lemma 3.6 and valuation profile (5) (pp. 12-13), Definition 3.16 (p. 17)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.6 does not carry over to signals equal to values** (arXiv:2602.09110v1, Section C,
p. 37: "Lemma 3.6 is essentially the same" under reserve prices set to γ-approximate signals,
Definition 3.16). Take the label assignment gadget (5) with two labels, scale `η > 0`, `M > 1` and
`K > 0`, and set every signal equal to the value, `sig_{ij} = v_{ij}`; this is a γ-approximate signal
for every `γ ∈ [0, 1]`. Then for every `μ ∈ [1, M)` the multipliers `(μ, 1)` are part of an
autobidding equilibrium, and for `μ > (2M + K)/(2 + K)` such an equilibrium violates both alternatives
of Lemma 3.6. -/
theorem lemma_3_6_signal_tie (η M K : ℝ) (hη : 0 < η) (hM : 1 < M) (hK : 0 < K) :
    let I : Instance (Fin 2) (Option (Fin 2)) :=
      { labelGadget (Fin 2) η M K with signal := (labelGadget (Fin 2) η M K).val }
    (∀ γ : ℝ, γ ≤ 1 → I.GammaSignals γ) ∧
    ∀ μ : ℝ, 1 ≤ μ → μ < M →
      ∃ x : Fin 2 → Option (Fin 2) → ℝ, I.IsEquilibrium ![μ, 1] x ∧
        ((M * 2 + K) / (2 + K) < μ →
          ¬ ((∀ σ, (![μ, 1] : Fin 2 → ℝ) σ ≤ (M * 2 + K) / (2 + K)) ∨
            (∃ σ, (![μ, 1] : Fin 2 → ℝ) σ = M ∧
              ∀ σ', σ' ≠ σ → (![μ, 1] : Fin 2 → ℝ) σ' ≤ 1 + (M + 2) / K))) := by
  sorry

end AutobidInapprox
