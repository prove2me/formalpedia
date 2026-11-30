-- Prove2me | Theorems.hex_e7.hex_37.Thm_formB_test_symm
-- name    : formB_test_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:04.108748+00:00
-- url     : https://prove2.me/theorems/e7370b76-349d-57d1-9a69-ecb154f98e53
-- title:
--   form B test symm: form B test symm
-- statement:
--   The form B test symm construction uses the form B test symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8284-L8287
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8284-L8287

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem formB_test_symm {p q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : formB p q = formB q p := by sorry
