-- Prove2me | Theorems.hex_de.hex_d4.Thm_SqueezeSense_lemma_40
-- name    : SqueezeSense.lemma_40
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:36.598881+00:00
-- url     : https://prove2.me/theorems/ded47bbe-4955-5d36-8c3c-0f291d602087
-- title:
--   Lemma 40 — leafwise Walsh–Fourier bound for CV Hypothesis Testing
-- statement:
--   Fix $c\in[T]$ and distributions $p,q$ on $\{0,1\}^T$ whose marginals coincide on every set of at most $T-c$ coordinates. Let $\mathcal T$ be a $T$-time tree, and for every node $u$ and $\sigma\in\{0,1\}^{\tau(u)}$ let
--   $$A^{(u)}_\sigma(y)=\mathbb E_{\xi\in\{0,1\}^{\tau(u)}}(-1)^{\xi\cdot\sigma}p^{(u)}_\xi(y)\qquad\text{(H99)},$$
--   with the amplitude-averaged local laws (H96). Then for every leaf $l$,
--   $$\big|P_p(l)-P_q(l)\big|\le\|p-q\|_1\sum_{s:\,|s|>T-c}\ \prod_{i=1}^{N(l)}\Big|A^{(u^{(l)}_{i-1})}_{s^{(l)}_i}\big(y^{(l)}_i\big)\Big|\qquad\text{(H100)},$$
--   where $s=(s^{(l)}_1,\dots,s^{(l)}_{N(l)})$ is decomposed along the branch.
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 40, p. 85

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 40: in the CV Hypothesis Testing analysis (`c ∈ [T]`, `p`, `q` with matching marginals on
every set of at most `T - c` coordinates), for every `T`-time tree `𝒯` and every leaf `l`,
`|P_p(l) - P_q(l)| ≤ ‖p - q‖₁ Σ_{s : |s| > T - c} Π_i |A^{(u_{i-1})}_{s_i}(y_i)|` (H100), with
`A_σ^{(u)}(y) = E_ξ (-1)^{ξ·σ} p_ξ^{(u)}(y)` (H99) for the amplitude-averaged local laws (H96)
and `s_i` the restriction of `s` to the bins of the `i`-th node of the branch. -/
theorem lemma_40 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (hB : B.IsTTimeTree T) (l : List TOut) :
    ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s),
          B.walshProdHT (vz z) (extendBits s) 0 l) := by sorry

end SqueezeSense
