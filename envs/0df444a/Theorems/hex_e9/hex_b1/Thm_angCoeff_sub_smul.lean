-- Prove2me | Theorems.hex_e9.hex_b1.Thm_angCoeff_sub_smul
-- name    : angCoeff_sub_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:59.726805+00:00
-- url     : https://prove2.me/theorems/e9b139b3-8588-51b0-a1b7-581a4b912261
-- title:
--   ang Coeff sub smul: ang Coeff sub smul
-- statement:
--   The ang Coeff sub smul construction uses the ang Coeff sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3207-L3220
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3207-L3220

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem angCoeff_sub_smul {f g : ℂ → ℂ} {ρ : ℝ} (hf : Continuous fun θ : ℝ => f (ρ * cexp (θ * I)))
    (hg : Continuous fun θ : ℝ => g (ρ * cexp (θ * I))) (c : ℂ) (n : ℤ) :
    angCoeff (fun z => f z - c * g z) n ρ = angCoeff f n ρ - c * angCoeff g n ρ := by sorry
