-- Prove2me | Theorems.hex_df.hex_06.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_swap
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:01:07.335369+00:00
-- url     : https://prove2.me/theorems/df066eea-10a2-5198-b26b-3f7efbff9c58
-- title:
--   Weighted log-odds pooling: swapping the weights preserves worst-case regret
-- statement:
--   **Swapping the experts in weighted log-odds pooling.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). The weighted log-odds aggregator $f_{\alpha,\beta}$ is defined by $\operatorname{logit}f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2$, with the boundary convention of Definition 3.1.
--
--   For all real $\alpha,\beta$,
--   $$R_{\mathrm{Gen}}(f_{\alpha,\beta})=R_{\mathrm{Gen}}(f_{\beta,\alpha}).$$
--
--   The two experts play symmetric roles in the class of all information structures, so only the unordered pair of weights matters. Results proved for weights $(\alpha,\beta)$ transfer to $(\beta,\alpha)$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and Section 4.2, Corollary 4.2 (p. 18-19): log-odds aggregation, general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_swap (α β : ℝ) :
    RegGen.{u} (fAlphaBeta α β) = RegGen.{u} (fAlphaBeta β α) := by sorry
end PriorAgnosticAgg
