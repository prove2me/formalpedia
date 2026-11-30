-- Prove2me | Theorems.hex_ff.hex_53.Thm_greenPotD_sub
-- name    : greenPotD_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:13.863585+00:00
-- url     : https://prove2.me/theorems/ff53c218-8376-5e03-ab3b-c81ec327e879
-- title:
--   green Pot D sub: green Pot D sub
-- statement:
--   The green Pot D sub construction uses the green Pot D sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L122-L126
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L122-L126

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem greenPotD_sub {f g : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hg : MemLp g 2 (volume.restrict (ball (0 : ℂ) 1))) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : greenPotD (fun η => f η - g η) w = greenPotD f w - greenPotD g w := by sorry
