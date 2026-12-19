-- Prove2me | Theorems.hex_ec.hex_17.Thm_AutobidInapprox_reserve_gadget_cost
-- name    : AutobidInapprox.reserve_gadget_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:23:49.950019+00:00
-- url     : https://prove2.me/theorems/ec170468-c866-5393-9f99-a6cf22fd29b8
-- title:
--   Reserve gadget equilibrium: welfare $2r+v$, revenue $3r$ (footnote 13)
-- statement:
--   This quantifies footnote 13 of the paper: "If one incorporates these auxiliary autobidders in the reduction of Section 3, the welfare and revenue changes by an additive factor $O(\eta)$ since they only affect the low-stake gadgets."
--
--   Consider the reserve price gadget of Table 6 (Li and Tang, 2024) with simulated reserve $r>0$, target value $v\ge r$ and multiplier bound $M>2$. Then there is an autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ with $\boldsymbol m=(1,2,M)$ such that:
--
--   1. the target autobidder wins the target item and pays exactly $r$;
--   2. the welfare is $\mathrm{LWel}(\boldsymbol x)=2r+v$;
--   3. the revenue is $\mathrm{Rev}(\boldsymbol m,\boldsymbol x)=3r$.
--
--   Compared with a genuine reserve price $r$, under which the target autobidder alone yields welfare $v$ and revenue $r$, the two auxiliary autobidders add exactly $2r$ to both welfare and revenue. In the reduction, reserve prices appear only inside $\eta$-scaled gadgets, where $r=O(\eta)$, so the additive change is $O(\eta)$ per gadget.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B, Table 6, Lemma B.1 and footnote 13 (p. 37)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

namespace AutobidInapprox

/-- **The reserve gadget only costs `O(r)`** (arXiv:2602.09110v1, Table 6, Lemma B.1 and
footnote 13, p. 37). For `r > 0`, `v ≥ r`, `M > 2` the reserve gadget has an autobidding equilibrium
with multipliers `(1, 2, M)` in which the target autobidder wins the target item at price `r`, the
welfare is `2r + v` and the revenue is `3r`: the two auxiliary autobidders add exactly `2r` to the
welfare and `2r` to the revenue. -/
theorem reserve_gadget_cost (r v M : ℝ) (hr : 0 < r) (hv : r ≤ v) (hM : 2 < M) :
    ∃ x : Fin 3 → Fin 3 → ℝ, (reserveGadget r v M).IsEquilibrium ![1, 2, M] x ∧ x 2 2 = 1 ∧
      (reserveGadget r v M).price ![1, 2, M] 2 2 = r ∧
      (reserveGadget r v M).welfare x = 2 * r + v ∧
      (reserveGadget r v M).revenue ![1, 2, M] x = 3 * r := by sorry

end AutobidInapprox
