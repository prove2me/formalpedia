-- Prove2me | Theorems.hex_fb.hex_9c.Thm_RecGaussColoring_Main_T15K_lemma_1_3_robust
-- name    : RecGaussColoring.Main.T15K.lemma_1_3_robust
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:50:25.294521+00:00
-- url     : https://prove2.me/theorems/fb9c6e14-bbd8-585a-a1aa-2d57c384e33a
-- title:
--   Robust Lemma 1.3: KMS′ expectation or local covers (approximate colorings)
-- statement:
--   Robust form of Lemma 1.3 (KMS′ dichotomy) for approximately strict vector colorings.
--
--   Let $G$ be a graph on $n$ vertices and $v_1,\dots,v_n\in\mathbb R^d$ unit vectors such that, for some $0\le\kappa<1/2$,
--   $$\big|\langle v_i,v_j\rangle+\tfrac12\big|\le\kappa\qquad\text{for every edge } ij.$$
--   Let $t>0$, let $g\sim N(0,I_d)$, let $S=\{i:\langle g,v_i\rangle\ge t\}$ be the selected set, and let $M$ be any rule choosing a maximal matching of $G[S]$; the KMS′ output is $S$ minus the matched vertices. Then either
--   $$\mathbb E\,|\text{output}|\ \ge\ \frac n2\,\bar\Phi(t),$$
--   or there is a nonempty $W\subseteq[n]$ such that every $i\in W$ satisfies
--   $$\Pr_g\Big[\exists j\in W,\ ij\in E:\ \langle g,x_{ij}\rangle\ \ge\ t\sqrt{\tfrac{3/2-\kappa}{1/2+\kappa}}\Big]\ \ge\ \frac14,\qquad x_{ij}=\frac{v_j-\langle v_i,v_j\rangle v_i}{\sqrt{1-\langle v_i,v_j\rangle^2}}.$$
--
--   For $\kappa=0$ the threshold is $\sqrt3\,t$ and $x_{ij}$ is the edge direction of (1.1), recovering Lemma 1.3 (with the constants $1/2$ and $1/4$ in place of $1/4$ and $1/8$). This is the form needed when the vector coloring comes from an approximate SDP solution.
-- source:
--   Narang–Tang, STOC 2027 #295, Lemma 1.3 (p. 4) and its proof; robust variant for edge inner products within κ of -1/2

import Definitions.hex_51.hex_34.Def_RecGaussColoring_T15K_Robust

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15K

/-- Robust Lemma 1.3 (p. 4): unit vectors whose edge inner products are within `κ < 1/2` of
`-1/2`; the local covers use normalized directions at threshold `t·√((3/2-κ)/(1/2+κ))`. -/
theorem lemma_1_3_robust (I : Graph3) (d : ℕ) (v : Fin I.n → Space d)
    (hv1 : ∀ i, ‖v i‖ = 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ) (t : ℝ) (ht : 0 < t)
    (M : MatchingSelector I) (hM : ValidSelector I M) :
  (I.n : ℝ)/2 * PhiTail t ≤ kmsExpectation I v t M ∨
    ∃ W : Finset (Fin I.n), W.Nonempty ∧ ∀ i ∈ W,
      IsCover (robustDirections I v W i) (t * Real.sqrt ((3/2 - κ)/(1/2 + κ))) (1/4) := by sorry

end RecGaussColoring.Main.T15K
