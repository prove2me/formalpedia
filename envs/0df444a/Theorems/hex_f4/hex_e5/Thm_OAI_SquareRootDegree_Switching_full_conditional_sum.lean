-- Prove2me | Theorems.hex_f4.hex_e5.Thm_OAI_SquareRootDegree_Switching_full_conditional_sum
-- name    : OAI.SquareRootDegree.Switching.full_conditional_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T01:54:58.392532+00:00
-- url     : https://prove2.me/theorems/f4e5ddfc-9e99-4e97-b91f-7accde6f7cfe
-- title:
--   Tower property for the switched observation: $g$ may be replaced by $\mathbb E[g\mid F]$ in the total sum
-- statement:
--   Let $\alpha$ be a finite nonempty set of inputs, $\beta$ a finite set of labels, $\iota$ a finite index set and $F:\alpha\to\beta$ a labelling. Consider the finite product set of points $((u,z),y)$ with $u\in\alpha$, old coordinates $z=(z_i)_{i\in\iota}\in\alpha^\iota$ and a new coordinate $y\in\alpha$, carrying the uniform distribution. Let $A$ be any predicate on old label tuples $\big(b,(b_i)_{i\in\iota}\big)\in\beta\times\beta^\iota$, and define the switched observation, with values in the disjoint union $(\beta\times\beta^\iota)\sqcup\beta$,
--   $$O((u,z),y)=\begin{cases}F(y) & \text{if } A\big(F(u),(F(z_i))_{i\in\iota}\big)\text{ holds},\\ \big(F(u),(F(z_i))_{i\in\iota}\big) & \text{otherwise}.\end{cases}$$
--   Thus, outside the event $A$ the old labels are revealed, and on the event only the label of the new coordinate is revealed. For $g:\alpha\to\mathbb R$ let $S_g((u,z),y)=g(u)+\sum_{i\in\iota}g(z_i)+g(y)$ be the total sum, and let $\hat g(a)=\mathbb E[g\mid F=F(a)]$ be the conditional average of $g$ given its label (uniform $a\in\alpha$). For a function $h$ on the product set, $\mathbb E[h\mid O]$ denotes the function whose value at a point $\omega$ is the uniform average of $h$ over the cell $\{O=O(\omega)\}$. Then
--
--   $$
--   \mathbb E\big[S_g\,\big|\,O\big]=\mathbb E\big[S_{\hat g}\,\big|\,O\big]\qquad\text{pointwise on the product set.}
--   $$
--
--   Because the switched observation depends on the inputs only through their labels, each coordinate function $g$ in the total sum may be replaced by its label-conditional average $\hat g$. This reduces the score of the switched observation to the label-conditional values of $g$, which is what the analysis of switching steps needs.
--
--   **Formalization Note** The product set is `FullSpace α ι = (α × (ι → α)) × α`, the observation is `observation F A` with values in `EventSpace β ι ⊕ β`, the total sum is `totalSum g`, and conditional averages are `conditionalAverage` (cell moment divided by cell mass; the cell of a point always has positive mass).
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BooleanFunctions/Switching.lean#L148-L163

import Mathlib
import Definitions.hex_97.hex_b6.Def_SquareRootDegree
import Definitions.hex_c7.hex_49.Def_OAI_Combinatorics_BooleanFunctions_Walsh
import Definitions.hex_73.hex_c1.Def_OAI_Combinatorics_BooleanFunctions_Conditioning
import Definitions.hex_9d.hex_0c.Def_OAI_Combinatorics_BooleanFunctions_Blocks
import Definitions.hex_16.hex_52.Def_OAI_Combinatorics_BooleanFunctions_Projection
import Definitions.hex_6a.hex_bd.Def_OAI_Combinatorics_BooleanFunctions_FiniteCLT
import Definitions.hex_5f.hex_a5.Def_OAI_Combinatorics_BooleanFunctions_Observations
import Definitions.hex_8f.hex_65.Def_OAI_Combinatorics_BooleanFunctions_SmoothGaussian
import Definitions.hex_95.hex_1d.Def_OAI_Combinatorics_BooleanFunctions_SmoothSelector
import Definitions.hex_5b.hex_d5.Def_OAI_Combinatorics_BooleanFunctions_GaussianGain
import Definitions.hex_1a.hex_c3.Def_OAI_Combinatorics_BooleanFunctions_MomentTransfer
import Definitions.hex_89.hex_06.Def_OAI_Combinatorics_BooleanFunctions_SoftEvent
import Definitions.hex_1c.hex_07.Def_OAI_Combinatorics_BooleanFunctions_Switching

open OAI OAI.SquareRootDegree OAI.SquareRootDegree.Switching
open scoped BigOperators Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Real
attribute [local instance] Classical.propDecidable
variable {α β ι : Type*} [Fintype α] [Nonempty α] [Fintype β] [Fintype ι] [DecidableEq ι]

theorem OAI.SquareRootDegree.Switching.full_conditional_sum (F : α → β) (A : EventSpace β ι → Prop) (g : α → ℝ) :
    conditionalAverage (observation F A) (totalSum g) =
      conditionalAverage (observation F A) (totalSum (conditionalAverage F g)) := by sorry
