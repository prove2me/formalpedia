-- Prove2me | Theorems.hex_dc.hex_a9.Thm_P06_MycielskiDegreeGrowthResult
-- name    : P06_MycielskiDegreeGrowthResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T13:41:39.478403+00:00
-- url     : https://prove2.me/theorems/dca920c1-79d7-5799-abce-20938a7004af
-- title:
--   Conditional Mycielski degree recurrence bound
-- statement:
--   For any natural-number degree sequence whose base value is at most 4 and whose successive values satisfy d(t+1) ≤ 3(d(t)−1)+3(t+2)+2, the sequence is bounded by the exact recurrence solution. The exact formulas are 4·degreeBound(t)+6t+13=29·3^t and vertexCount(n0,t)+1=(n0+1)·2^t, yielding 4d(t)≤29(vertexCount(n0,t)+1)^2. These are conditional arithmetic consequences only: the theorem does not prove that certificates on actual Mycielski graphs satisfy the recurrence and does not establish circuit-size or construction-time bounds.
-- source:
--   MycielskiDegreeGrowth arithmetic recurrence artifact; no claim about actual certificate recurrence or construction costs.

import Definitions.hex_45.hex_e5.Def_P06_MycielskiDegreeGrowthModel
open MycielskiDegreeGrowth

theorem P06_MycielskiDegreeGrowthResult (d : Nat → Nat) (n0 : Nat)
    (hbase : d 0 ≤ 4)
    (hstep : ∀ t, d (t + 1) ≤ degreeStep (d t) (t + 2)) :
    (∀ t, d t ≤ degreeBound t) ∧
    (∀ t, 4 * degreeBound t + 6 * t + 13 = 29 * 3 ^ t) ∧
    (∀ t, vertexCount n0 t + 1 = (n0 + 1) * 2 ^ t) ∧
    (∀ t, 4 * d t ≤ 29 * (vertexCount n0 t + 1) ^ 2) := by sorry
