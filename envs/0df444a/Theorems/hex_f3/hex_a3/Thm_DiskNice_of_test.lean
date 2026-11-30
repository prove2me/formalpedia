-- Prove2me | Theorems.hex_f3.hex_a3.Thm_DiskNice_of_test
-- name    : DiskNice.of_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:56.502082+00:00
-- url     : https://prove2.me/theorems/f3a30697-5f1e-5dca-b581-7d57949db4d1
-- title:
--   Disk Nice: of test
-- statement:
--   The Disk Nice construction uses the of test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8250-L8252
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8250-L8252

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}

theorem DiskNice.of_test (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : DiskNice q := by sorry
