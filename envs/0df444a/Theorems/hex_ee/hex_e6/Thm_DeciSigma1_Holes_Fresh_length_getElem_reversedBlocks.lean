-- Prove2me | Theorems.hex_ee.hex_e6.Thm_DeciSigma1_Holes_Fresh_length_getElem_reversedBlocks
-- name    : DeciSigma1.Holes.Fresh.length_getElem_reversedBlocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:53:32.547543+00:00
-- url     : https://prove2.me/theorems/eee6909b-cbb3-4aed-a072-8ddf6273b027
-- title:
--   Fresh: length get Elem reversed Blocks
-- statement:
--   The Fresh construction uses the length get Elem reversed Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Parsing.lean#L414-L424
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Parsing.lean#L414-L424

module
public import Definitions.hex_60.hex_2d.Def_LeanPool_DeciSigma1_Holes_Fresh_Hierarchy
public import Mathlib.Order.Nat
public import Mathlib.Algebra.GroupWithZero.Nat
public import Definitions.hex_13.hex_d9.Def_LeanPool_DeciSigma1_Holes_Fresh_Parsing
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ}

theorem DeciSigma1.Holes.Fresh.length_getElem_reversedBlocks {W : Fin k → List α} {t : ℕ}
    {o : Fin k × ℕ × ℕ} (ho : o ∈ upperOccurrences W t) {d : ℕ}
        (hd : d < (reversedBlocks W t o).length) :
    (reversedBlocks W t o)[d].length = depthCut W t o d - depthCut W t o (d + 1) := by sorry
