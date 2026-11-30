-- Prove2me | Theorems.hex_ff.hex_6f.Thm_OAI_LipschitzCounterexample_Criterion_assemble
-- name    : OAI.LipschitzCounterexample.Criterion.assemble
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T19:30:59.102912+00:00
-- url     : https://prove2.me/theorems/ff6f0f71-265f-48a2-abbd-22926adfa549
-- title:
--   Assembling the Lipschitz-equivalent, non-isomorphic Banach spaces
-- statement:
--   Let $U$ be a separable real Banach space and $W=U\oplus_2\ell^2$. Suppose:
--   - $h:W\to U$ is a bijection with $h(0)=0$, $h$ is $\frac{26}{25}$-Lipschitz and $h^{-1}$ is $\frac{25}{24}$-Lipschitz;
--   - $q:\mathcal F(W)\to U$ is a bounded operator with $\|q\|\le\frac{51}{25}$ and $q(\delta_x)=h(x)-x_U$;
--   - $\mathcal F(W)$ is weakly sequentially complete and $q$ is completely continuous.
--
--   Then the main claim holds: there are separable Banach spaces $X,Y$ and a bijection $\Psi:X\to Y$ with
--   $$
--   \tfrac4{21}\|s-t\|\le\|\Psi(s)-\Psi(t)\|\le\tfrac{76}{25}\|s-t\| ,
--   $$
--   $X$ contains an isometric copy of $c_0(\ell^2)$, $Y$ contains no isomorphic copy of $c_0(\ell^2)$, and hence $X,Y$ are not linearly isomorphic.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/BanachAssembly.lean#L46-L84

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.Criterion
universe uE uX uY
open WeakSequences
open scoped NNReal

theorem OAI.LipschitzCounterexample.Criterion.assemble {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    (q : Free U RealL2 →L[ℝ] U)
    (h : Domain U RealL2 ≃ U)
    (hlin : ∀ x : Domain U RealL2, q (FreeSpace.point x) = h x - x.fst)
    (h0 : h 0 = 0)
    (hh : LipschitzWith (26/25) h) (hi : LipschitzWith (25/24) h.symm)
    (hq : ‖q‖ ≤ 51/25)
    (hA : WeakSequentiallyComplete (Free U RealL2))
    (hcc : CompletelyContinuous q) : MainClaim := by sorry
