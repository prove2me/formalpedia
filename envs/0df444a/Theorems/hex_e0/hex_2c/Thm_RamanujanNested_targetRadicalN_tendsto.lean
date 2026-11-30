-- Prove2me | Theorems.hex_e0.hex_2c.Thm_RamanujanNested_targetRadicalN_tendsto
-- name    : RamanujanNested.targetRadicalN_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:00:36.926291+00:00
-- url     : https://prove2.me/theorems/e02c5e10-0b7d-5a2e-8b47-aabecff8a2bb
-- title:
--   Ramanujan Nested: target Radical N tendsto
-- statement:
--   **Convergence to exactly `t`, at any root order `n \ge 2`.** Generalizes
--   `targetRadical_tendsto` (`TargetRadical.lean`, `n=2`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L192-L211
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L192-L211

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadicalN_tendsto {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) :
    Filter.Tendsto (fun d => rollUpN n (fun _ => targetCoeffN n t) T d) Filter.atTop (nhds t) := by sorry
