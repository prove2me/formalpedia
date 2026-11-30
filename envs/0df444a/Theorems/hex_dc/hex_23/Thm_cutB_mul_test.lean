-- Prove2me | Theorems.hex_dc.hex_23.Thm_cutB_mul_test
-- name    : cutB_mul_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:14:56.247315+00:00
-- url     : https://prove2.me/theorems/dc235f64-8b87-4441-b31d-868060c012ce
-- title:
--   cut B mul test: cut B mul test
-- statement:
--   The cut B mul test construction uses the cut B mul test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L30-L43
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L30-L43

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem cutB_mul_test {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) : (fun x => cutB t x * g x) ∈ testFunctions (ball (0 : ℂ) 1) := by sorry
