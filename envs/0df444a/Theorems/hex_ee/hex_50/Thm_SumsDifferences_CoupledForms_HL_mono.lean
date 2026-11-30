-- Prove2me | Theorems.hex_ee.hex_50.Thm_SumsDifferences_CoupledForms_HL_mono
-- name    : SumsDifferences.CoupledForms.HL_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:15.967671+00:00
-- url     : https://prove2.me/theorems/ee50d141-9b67-5dd3-87e4-8f7fc380cd2a
-- title:
--   Coupled Forms: HL mono
-- statement:
--   **Monotonicity**: adding forms does not decrease the joint entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L397-L400
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L397-L400

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HL_mono (Γ : Finset (G × G)) (l₁ l₂ : List V4) : HL Γ l₁ ≤ HL Γ (l₁ ++ l₂) := by sorry
