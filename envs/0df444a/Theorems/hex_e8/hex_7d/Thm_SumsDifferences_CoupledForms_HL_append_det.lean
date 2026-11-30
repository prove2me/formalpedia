-- Prove2me | Theorems.hex_e8.hex_7d.Thm_SumsDifferences_CoupledForms_HL_append_det
-- name    : SumsDifferences.CoupledForms.HL_append_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:41.837181+00:00
-- url     : https://prove2.me/theorems/e87d131b-47e5-5d6a-9479-8dccc5017ade
-- title:
--   Coupled Forms: HL append det
-- statement:
--   Appending forms determined by `l₁` does not change the joint entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L410-L415
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L410-L415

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

theorem SumsDifferences.CoupledForms.HL_append_det {Γ : Finset (G × G)} {l₁ l₂ : List V4} (h : ∀ f ∈ l₂, Det Γ l₁ f) :
    HL Γ (l₁ ++ l₂) = HL Γ l₁ := by sorry
