-- Prove2me | Theorems.hex_e8.hex_c4.Thm_RamanujanNested_linearCoeffN_bounded_tight
-- name    : RamanujanNested.linearCoeffN_bounded_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:02:52.945416+00:00
-- url     : https://prove2.me/theorems/e8c49040-c439-48bc-a292-2f22388253b5
-- title:
--   Ramanujan Nested: linear Coeff N bounded tight
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L92-L97
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L92-L97

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeffN_bounded_tight {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧
      rollUpN n (linearCoeff m N) 1 d ≤ N + tightShift m := by sorry
