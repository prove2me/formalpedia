-- Prove2me | Theorems.hex_fc.hex_b1.Thm_ScroogeSRQC_Main_lemma_1
-- name    : ScroogeSRQC.Main.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:50.775251+00:00
-- url     : https://prove2.me/theorems/fcb15688-1b64-5b8d-aa2e-faeb680efc43
-- title:
--   Lemma 1 — under the Scrooge Hypothesis, conditionals are local: $\mathbb E\sum_{x_{A_1}}|p_{A_1|BC}-p_{A_1|B}|$ is exponentially small after tracing out $A_2$
-- statement:
--   **Lemma 1.** Suppose the (Haar) Scrooge Hypothesis holds with threshold depth $d^*$, and let $d>d^*$. There are constants $K,a_1,c_2,c_3>0$ with the following property. Let $U$ be a depth-$d$ 2D brickwork circuit on a $\sqrt n\times\sqrt n$ grid of qubits in which each two-qubit gate is Haar random, and let the qubits be partitioned as $[n]=ABC$ with $A=A_1A_2$, where $C$ contains an $l_C\times l_C$ square of qubits. Then
--   $$\mathbb E_U\,\mathbb E_{x_Bx_C\sim p_{BC}}\sum_{x_{A_1}}\big|p_{A_1|BC}(x_{A_1}|x_Bx_C)-p_{A_1|B}(x_{A_1}|x_B)\big|\le2^{|A_1|/2}K\Big(n^{a_1}e^{-c_2\min\{l_C,\mathrm{dist}(A,C)\}}+e^{-c_3\min\{|\partial A_2|,|\partial A|\}}\Big).$$
--
--   After marginalizing over a large region $A_2$, conditional distributions of the output of a shallow 2D random circuit can be computed locally: this is the key property behind the paper's classical simulation of noisy shallow circuits (Theorem 1, Claim 1).
--
--   Differences from the source:
--   - reading: poly(n) e^{−Ω(min{l_C, dist(A,C)})} + e^{−Ω(min{|∂A2|, |∂A|})} → K(n^{a1} e^{−c2 min{l_C, dist(A,C)}} + e^{−c3 min{|∂A2|, |∂A|}}) with K, a1, c2, c3 > 0 depending only on d and the hypothesis; reason: standard meaning of poly and Ω; the proof's (A34) carries an O(·) factor on the second term, and without a prefactor the bound cannot follow from the hypothesis when min{|∂A2|, |∂A|} is small
--   - reading: 'Suppose the Scrooge hypothesis holds', depth d > d* → the hypothesis ScroogeHypothesisHaar d* (constants depending only on d and k) taken as an assumption, and d > d*; reason: the hypothesis is the paper's conjecture, pinned as in its definition
--   - encoding: E_{x_B x_C ∼ p_BC} of conditionals → Σ_x p(x)·(sum over x_{A1}), with conditionals as real quotients; reason: outcomes with p_BC(x_B x_C) = 0 carry weight 0, so the convention for zero denominators does not enter
--   - encoding: |∂X| = 'number of qubits on the boundary of X', dist(X, Y) = 'length of the shortest path' → qubits of X with a grid neighbour outside X; minimum L1 distance (0 if a set is empty); reason: readings of PDF pp. 3, 47 (footnote [38], Fig. 3: |∂A| = |A| for the top row)
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, PDF p. 5, Lemma 1, Eq. (8); proof Appendix A 2, PDF pp. 14–16

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
import Definitions.hex_36.hex_53.Def_ScroogeSRQC_Main_Hypothesis
import Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-- **Lemma 1** (arXiv:2608.12255v1, PDF p. 5, Eq. (8); proof in Appendix A 2, PDF pp. 14–16).
Suppose the (Haar) Scrooge Hypothesis holds with threshold depth `d*`, and let `d > d*`. There
are constants `K, a₁, c₂, c₃ > 0` such that for every depth-`d` 2D brickwork circuit `U` on an
`m × m` grid (`n = m²`) with Haar-random two-qubit gates and every partition `[n] = A1 A2 B C`
in which `C` contains an `l_C × l_C` square,
`E_U E_{x_B x_C ∼ p_BC} Σ_{x_{A1}} |p_{A1|BC}(x_{A1}|x_B x_C) - p_{A1|B}(x_{A1}|x_B)|
  ≤ 2^{|A1|/2} K (n^{a₁} e^{-c₂ min(l_C, dist(A,C))} + e^{-c₃ min(|∂A2|, |∂A|)})`,
where `A = A1 ∪ A2`. -/
theorem lemma_1 (dstar : ℕ) (hSH : ScroogeHypothesisHaar dstar) (d : ℕ) (hd : dstar < d) :
    ∃ K a1 c2 c3 : ℝ, 0 < K ∧ 0 < a1 ∧ 0 < c2 ∧ 0 < c3 ∧
      ∀ (m : ℕ) (A1 A2 B C : Finset (GQ m)), Disjoint A1 A2 → IsPartition3 (A1 ∪ A2) B C →
      ∀ lC : ℕ, ContainsSquare C lC →
        expCondGap haarGateLaw m d A1 B C ≤
          (2 : ℝ) ^ ((A1.card : ℝ) / 2) * K *
            (((m : ℝ) ^ 2) ^ a1 * Real.exp (-c2 * (min lC (setDist (A1 ∪ A2) C) : ℕ)) +
              Real.exp (-c3 * (min (bdry A2).card (bdry (A1 ∪ A2)).card : ℕ))) := by sorry

end ScroogeSRQC.Main
