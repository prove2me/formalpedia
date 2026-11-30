-- Prove2me | Theorems.hex_de.hex_14.Thm_norm_exp_neg_int_mul_I
-- name    : norm_exp_neg_int_mul_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:53:18.72155+00:00
-- url     : https://prove2.me/theorems/de14f422-2d32-56e0-bccb-edab21e4472b
-- title:
--   norm exp neg int mul I: norm exp neg int mul I
-- statement:
--   The norm exp neg int mul I construction uses the norm exp neg int mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2082-L2084
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2082-L2084

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_exp_neg_int_mul_I (n : ℤ) (θ : ℝ) : ‖cexp (-(n * θ * I))‖ = 1 := by sorry
