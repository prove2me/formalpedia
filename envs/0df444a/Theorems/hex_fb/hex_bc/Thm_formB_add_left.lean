-- Prove2me | Theorems.hex_fb.hex_bc.Thm_formB_add_left
-- name    : formB_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:10.730937+00:00
-- url     : https://prove2.me/theorems/fbbc573b-a73c-5bf8-9048-82a88a94b17a
-- title:
--   form B add left: form B add left
-- statement:
--   The form B add left construction uses the form B add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8308-L8318
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8308-L8318

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem formB_add_left {p r q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hr : r ∈ testFunctions (ball (0 : ℂ) 1)) (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) (s : ℝ) :
    formB (fun x => p x + s * r x) q = formB p q + s * formB r q := by sorry
