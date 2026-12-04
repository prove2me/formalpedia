-- Prove2me | Theorems.hex_e4.hex_4b.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T19:44:28.562162+00:00
-- url     : https://prove2.me/theorems/e44bf584-075d-5f0e-904a-795e70e043c8
-- title:
--   QED-M032: arithmetic core of the padded pruned five-term recursion
-- statement:
--   **The arithmetic core of the pruned five-term recursion on a padded instance.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a constant $C>0$, with $A$ well formed in the usual sense, such that the following holds for every padded instance $x$, every word size $w$ and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w (bandedEnc x) s`, where `bandedEnc x` is the banded layout of `QED_M032_Banded`.  The program halts within
--   $$
--   \left\lfloor C\left(4\,\mathrm{leafOps}(c,y,N,D)+\mathrm{encodingOps}(c,N,D)+2\,\mathrm{setupOps}(c,N,D,|W|)\right)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   The program computes the $2m+1$ band encodings from the transposed layout, and for every tile runs the pruned recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the five-term partial-product tensor, returning the product at every visited leaf and copying the requested answers down.  This is the mathematical core of Theorem 5.1: the tensor, the pruning of the recursion tree and the exact leaf count.  The calling convention only fixes the input cells and register $0$, so the program initializes its own registers and scratch space.  Correctness is that of the five-term tensor, which computes exactly the requested entries.
--
--   **Formalization Note** The budget is the leaf, encoding and setup profile with the share of the encoding budget that belongs to the layout pass removed; together with the layout child it adds up to $4\,\mathrm{leafOps}+2\,\mathrm{encodingOps}+2\,\mathrm{setupOps}$, the budget of `thin_prod_offline_algorithm_recursion_padded`.  The child is strictly weaker than the parent: it assumes the transposed layout and has a smaller budget.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded

namespace OpenProblems.QEDM032

/-- The arithmetic core of the pruned five-term recursion: started on the banded layout of a
padded instance, a well-formed program computes the band encodings, runs the pruned recursion on
the `2L` levels with the five-term tensor, and outputs the requested entries within the leaf,
encoding and setup profile. -/
theorem thin_prod_offline_algorithm_recursion_padded_core (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w (bandedEnc x) s →
        ∃ out : List ℕ,
          RunsFrom A.prog w s
            (wrBudget C (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              2 * setupOps c x.N x.D x.pairs.length)) out ∧
          (PadProd ε K).Correct x out := by sorry
