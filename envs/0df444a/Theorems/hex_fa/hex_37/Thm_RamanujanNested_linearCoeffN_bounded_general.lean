-- Prove2me | Theorems.hex_fa.hex_37.Thm_RamanujanNested_linearCoeffN_bounded_general
-- name    : RamanujanNested.linearCoeffN_bounded_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:00:21.673089+00:00
-- url     : https://prove2.me/theorems/fa379a1e-b5da-48c6-95fd-569cb7fdd68e
-- title:
--   Ramanujan Nested: linear Coeff N bounded general
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L75-L78
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L75-L78

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeffN_bounded_general {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧ rollUpN n (linearCoeff m N) 1 d ≤ N + 1 := by sorry
