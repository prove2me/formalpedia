-- Prove2me | Theorems.hex_e6.hex_f7.Thm_BddSupp_fderiv_logPot
-- name    : BddSupp.fderiv_logPot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:39.221159+00:00
-- url     : https://prove2.me/theorems/e6f76f5c-93f9-5707-9c95-afb341b99896
-- title:
--   Bdd Supp: fderiv log Pot
-- statement:
--   The Bdd Supp construction uses the fderiv log Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5441-L5442
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5441-L5442

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.fderiv_logPot (hf : BddSupp f M ρ) : fderiv ℝ (logPot f) = gradPot f := by sorry
