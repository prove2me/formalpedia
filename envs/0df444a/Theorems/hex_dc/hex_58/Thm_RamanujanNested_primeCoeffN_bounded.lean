-- Prove2me | Theorems.hex_dc.hex_58.Thm_RamanujanNested_primeCoeffN_bounded
-- name    : RamanujanNested.primeCoeffN_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:29.860793+00:00
-- url     : https://prove2.me/theorems/dc58b69e-9256-5b07-8b6f-7c10f32bf294
-- title:
--   Ramanujan Nested: prime Coeff N bounded
-- statement:
--   Concrete instantiation, any root order: `r = 4`, `A = 17` (unchanged from
--   `PrimeChain.lean`, since the hypotheses transfer without modification).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L108-L118
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L108-L118

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.primeCoeffN_bounded (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    0 ≤ rollUpN n primeCoeff 1 d ∧ rollUpN n primeCoeff 1 d ≤ 17 := by sorry
