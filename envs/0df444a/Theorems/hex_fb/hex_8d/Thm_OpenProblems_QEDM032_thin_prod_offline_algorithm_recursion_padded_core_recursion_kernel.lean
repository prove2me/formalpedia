-- Prove2me | Theorems.hex_fb.hex_8d.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_recursion_kernel
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core_recursion_kernel
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T23:44:08.174684+00:00
-- url     : https://prove2.me/theorems/fb8d0178-172e-5231-a360-b0f2f4628220
-- title:
--   QED-M032: kernel of the recursion of the padded pruned five-term recursion
-- statement:
--   **Kernel of the recursion of the padded pruned five-term recursion.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a word-RAM program $A$ and a constant $C>0$ such that $A$ is well formed (every jump target lies inside it and it ends with `halt`), and for every padded instance $x$, every word size $w$, every pair of lists $e,e'$ with `QEDIsRecInput c x e e'` and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w e' s`, the program halts within
--   $$
--   \left\lfloor C\left(4\,\mathrm{leafOps}(c,y,N,D)+\mathrm{encodingOps}(c,N,D)+\mathrm{tileOps}(c,N,D,|W|)\right)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   Starting from the setup encoding and the appended good sets, the program reads the header, computes the $2m+1$ band encodings of the strings, and for every tile of the $N_0\times N_0$ grid runs the pruned five-term recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the five-term partial-product tensor, returning the product at every visited leaf and copying the requested answers down.  The good sets supplied in the input guarantee that every index of a squared run is read exactly once, which is the correctness of the five-term tensor.  The budget is the leaf, encoding and tiling profile: four times the paper's leaf count (the constant factor of the implementation), the band encodings and the tiling together with the output locations.
--
--   **Formalization Note** The child is strictly weaker than its parent `thin_prod_offline_algorithm_recursion_padded_core_recursion`: it assumes that the good sets have already been selected and appended, and its budget omits the `goodSetOps` share of the setup profile.  The degenerate case $D=1$ is included through the disjunct of `QEDIsRecInput` that makes $e'$ the banded layout alone; the recursion then runs on the single level.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 4.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded
import Definitions.hex_55.hex_2e.Def_QED_M032_Setup
import Definitions.hex_69.hex_66.Def_QED_M032_RecursionPlan

namespace OpenProblems.QEDM032

/-- The kernel of the recursion: given the setup encoding with the encodings of a full list of
good sets appended, a well-formed program computes the `2m+1` band encodings, runs the pruned
five-term recursion on the `2L` levels, tiles the output and copies the requested entries down,
within the leaf, encoding and tiling profile. -/
theorem thin_prod_offline_algorithm_recursion_padded_core_recursion_kernel
    (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (e e' : List ℕ) (s : WRCfg),
        QEDIsRecInput c x e e' →
        ReadyInput A.wc w e' s →
        ∃ out : List ℕ,
          RunsFrom A.prog w s
            (wrBudget C (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              tileOps c x.N x.D x.pairs.length)) out ∧
          (PadProd ε K).Correct x out := by sorry
