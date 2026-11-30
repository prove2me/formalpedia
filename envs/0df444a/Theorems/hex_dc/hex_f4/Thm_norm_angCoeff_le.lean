-- Prove2me | Theorems.hex_dc.hex_f4.Thm_norm_angCoeff_le
-- name    : norm_angCoeff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:40.713967+00:00
-- url     : https://prove2.me/theorems/dcf4c6a0-af07-5f7f-bdd0-42e13ecdf08a
-- title:
--   norm ang Coeff le: norm ang Coeff le
-- statement:
--   The norm ang Coeff le construction uses the norm ang Coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2102-L2106
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2102-L2106

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_angCoeff_le {g : ℂ → ℂ} {R' M : ℝ} (h : ∀ z ∈ closedBall (0 : ℂ) R', ‖g z‖ ≤ M)
    (n : ℤ) {ρ : ℝ} (hρ : |ρ| ≤ R') : ‖angCoeff g n ρ‖ ≤ M := by sorry
