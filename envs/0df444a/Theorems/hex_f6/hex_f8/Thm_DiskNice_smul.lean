-- Prove2me | Theorems.hex_f6.hex_f8.Thm_DiskNice_smul
-- name    : DiskNice.smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:34.044152+00:00
-- url     : https://prove2.me/theorems/f6f80cf7-c444-5ac6-a65d-258f86feda65
-- title:
--   Disk Nice: smul
-- statement:
--   The Disk Nice construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8092-L8094
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8092-L8094

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}

theorem DiskNice.smul (c : ℝ) (hw : DiskNice w) : DiskNice (fun z => c * w z) := by sorry
