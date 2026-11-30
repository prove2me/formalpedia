-- Prove2me | Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
-- name    : IsBesselSol.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:33:04.863581+00:00
-- url     : https://prove2.me/theorems/eeb76b86-f1c0-4647-baef-ebd1085c5000
-- title:
--   Is Bessel Sol: mono
-- statement:
--   The Is Bessel Sol construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2079-L2080
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2079-L2080

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem IsBesselSol.mono {k : ℝ} {n : ℤ} {R R' : ℝ} {f f' : ℝ → ℂ} (h : IsBesselSol k n R f f')
    (hR : R' ≤ R) : IsBesselSol k n R' f f' := by sorry
