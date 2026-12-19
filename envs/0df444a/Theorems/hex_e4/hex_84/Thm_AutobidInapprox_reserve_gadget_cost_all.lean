-- Prove2me | Theorems.hex_e4.hex_84.Thm_AutobidInapprox_reserve_gadget_cost_all
-- name    : AutobidInapprox.reserve_gadget_cost_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:38.102949+00:00
-- url     : https://prove2.me/theorems/e4846212-a713-5a1e-8af8-b51db14a0581
-- title:
--   Every equilibrium of the reserve gadget: welfare $2r+v$, revenue $3r$
-- statement:
--   This theorem determines the welfare and revenue of **every** autobidding equilibrium of the reserve price gadget of Li and Tang (Table 6). It makes precise footnote 13, which says that the auxiliary autobidders change welfare and revenue only by an additive amount.
--
--   The gadget has two auxiliary autobidders, a target autobidder and three items (multiplier cap $M$, no reserve prices):
--
--   | | Item 1 | Item 2 | Target item |
--   |---|---|---|---|
--   | Autobidder 1 | $0$ | $2r$ | $r$ |
--   | Autobidder 2 | $r/2$ | $r$ | $r/2$ |
--   | Target autobidder | $0$ | $0$ | $v$ |
--
--   **Statement.** Let $r > 0$, $v > r$ and $M > 2$. In every autobidding equilibrium $(m, x)$ of this instance:
--
--   1. the target autobidder wins the whole target item, $x_{T,\text{target}} = 1$, at price exactly $r$;
--   2. Autobidder 2 wins the whole of Item 1;
--   3. Autobidders 1 and 2 split Item 2 equally, $x_{1,2} = x_{2,2} = 1/2$;
--   4. the welfare equals $2r + v$;
--   5. the revenue equals $3r$.
--
--   So the gadget acts exactly as a reserve price $r$ on the target item. Beyond the target's own value $v$ and payment $r$, the auxiliary autobidders contribute exactly $2r$ to welfare and $2r$ to revenue in every equilibrium. After the reduction rescales values by $\eta$, this is the additive $O(\eta)$ change of footnote 13. The earlier result `reserve_gadget_cost` exhibited one such equilibrium; here the conclusion holds for all of them.
--
--   **Formalization Note** The instance is the platform definition `reserveGadget r v M : Instance (Fin 3) (Fin 3)` (autobidders and items indexed $0,1,2$ in the order of the table). Welfare and revenue are `Instance.welfare` and `Instance.revenue`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 6, Lemma B.1 and footnote 13 (p. 37)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Every equilibrium of the reserve gadget costs exactly `2r`** (arXiv:2602.09110v1, Table 6,
Lemma B.1 and footnote 13, p. 37). For `r > 0`, a target value `v > r` and `M > 2`, in **every**
autobidding equilibrium `(m, x)` of the reserve price gadget the target autobidder wins the whole
target item at price exactly `r`, Autobidder 2 wins Item 1, Autobidders 1 and 2 split Item 2
equally, the welfare is `2r + v` and the revenue is `3r`. Hence the auxiliary autobidders change
welfare and revenue only by the additive amount `2r` (which is `O(η)` once values are rescaled
by `η`). -/
theorem reserve_gadget_cost_all (r v M : ℝ) (hr : 0 < r) (hv : r < v) (hM : 2 < M)
    (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (heq : (reserveGadget r v M).IsEquilibrium m x) :
    x 2 2 = 1 ∧ (reserveGadget r v M).price m 2 2 = r ∧ x 1 0 = 1 ∧ x 0 1 = 1 / 2 ∧
      x 1 1 = 1 / 2 ∧ (reserveGadget r v M).welfare x = 2 * r + v ∧
      (reserveGadget r v M).revenue m x = 3 * r := by
  sorry

end AutobidInapprox
