-- Prove2me | Theorems.hex_e5.hex_fa.Thm_greenOp_apply
-- name    : greenOp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:25.147129+00:00
-- url     : https://prove2.me/theorems/e5faf749-a303-5068-b3db-df88cd79032e
-- title:
--   green Op apply: green Op apply
-- statement:
--   The green Op apply construction uses the green Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6884-L6886
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6884-L6886

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem greenOp_apply (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : greenOp ha hA f =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] greenOpFun a f := by sorry
