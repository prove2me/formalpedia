-- Prove2me | Theorems.hex_e2.hex_a4.Thm_DeciSigma1_Semantics_medianSym_mono
-- name    : DeciSigma1.Semantics.medianSym_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:31:00.766607+00:00
-- url     : https://prove2.me/theorems/e2a4ec01-1aba-494f-84ad-baf16a45ecdc
-- title:
--   Semantics: median Sym mono
-- statement:
--   The Semantics construction uses the median Sym mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Median.lean#L120-L123
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Median.lean#L120-L123

module
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Data.List.Induction
public import Mathlib.Order.MinMax
public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.SetLike
public import Definitions.hex_ac.hex_03.Def_LeanPool_DeciSigma1_Semantics_Median
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
open DeciSigma1.Semantics.Tree
variable {n : ℕ}

theorem DeciSigma1.Semantics.medianSym_mono {a a' b b' c c' : Sym}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    medianSym a b c ≤ medianSym a' b' c' := by sorry
