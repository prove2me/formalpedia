-- Prove2me | Theorems.hex_fb.hex_84.Thm_ExplainInfoDesign_rect_scheme_of_boxes
-- name    : ExplainInfoDesign.rect_scheme_of_boxes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:34.158788+00:00
-- url     : https://prove2.me/theorems/fb84f15a-d662-51c4-b68a-e628263fc4e8
-- title:
--   A rectangular policy realizing grid-separated centred boxes
-- statement:
--   Let $m\ge1$, $F$ the uniform prior on $[0,1]^m$, $u:[0,1]^m\to[0,1]$ upper semicontinuous, and let $D_i=\prod_k(a_{ik},b_{ik}]\subseteq[0,1]^m$, $i\in S$, be boxes with pairwise distinct integer labels $g_i\in\mathbb Z^m$ ordering them coordinatewise ($g_{ik}<g_{jk}\Rightarrow b_{ik}\le a_{jk}$), as in the box-partition lemma. If $K\ge\max(1,(2m+1)|S|)$, there is a $K$-rectangular policy $\pi^{\mathrm{rect}}$ (Section 4.2) with
--   $$\sum_{i\in S}\mathrm{Vol}(D_i)\;u\Big(\frac{a_i+b_i}{2}\Big)\ \le\ U(\pi^{\mathrm{rect}}).$$
--
--   Each box $D_i$ is one rectangle of the policy; under the uniform prior its signal has probability $\mathrm{Vol}(D_i)$ and posterior mean the centre $(a_i+b_i)/2$, and the remaining rectangles contribute nonnegatively.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, final step of the proof of Lemma 4.6 (p. 39)

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
open MeasureTheory Set

namespace ExplainInfoDesign

theorem rect_scheme_of_boxes (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ)
    (hu : IsUtility (cube m) u) (K : ℕ) {ι : Type*} (S : Finset ι) (a b : ι → Fin m → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i ≤ b i) (h1 : ∀ i ∈ S, b i ≤ 1)
    (g : ι → Fin m → ℤ) (hinj : Set.InjOn g S)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin m, g i k < g j k → b i k ≤ a j k)
    (hK : max 1 ((2 * m + 1) * S.card) ≤ K) :
    ∃ πr : Scheme (Fin m → ℝ) K, IsRectangular πr ∧
      ∑ i ∈ S, (∏ k, (b i k - a i k)) * u ((1 / 2 : ℝ) • (a i + b i)) ≤
        expUtil (unifCube m) u πr := by sorry

end ExplainInfoDesign
