-- Prove2me | Theorems.hex_e8.hex_fd.Thm_mass_sum
-- name    : mass_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:19:41.630165+00:00
-- url     : https://prove2.me/theorems/e8fd48c4-168b-552a-98cf-7cfda23917ef
-- title:
--   mass sum: mass sum
-- statement:
--   The mass sum construction uses the mass sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L499-L519
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L499-L519

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem mass_sum (hw : WeightOK a A) {j : ℕ} {ψ : Fin j → ℂ → ℝ}
    (hψ : ∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1)) (c : Fin j → ℝ) :
    ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * (∑ i, c i * ψ i x)) * (∑ i, c i * ψ i x) =
      ∑ i, ∑ l, c i * c l * gramM a ψ i l := by sorry
