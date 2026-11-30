-- Prove2me | Theorems.hex_e8.hex_e5.Thm_SumsDifferences_CoupledForms_form_add
-- name    : SumsDifferences.CoupledForms.form_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:31:31.899573+00:00
-- url     : https://prove2.me/theorems/e8e5ebba-57f6-428c-b8df-c1d73fc19371
-- title:
--   Coupled Forms: form add
-- statement:
--   The Coupled Forms construction uses the form add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L55-L56
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L55-L56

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
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.form_add (c d : V4) (q : (G × G) × (G × G)) : form (c + d) q = form c q + form d q := by sorry
