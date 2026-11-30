-- Prove2me | Theorems.hex_e5.hex_67.Thm_continuous_trc_herglotz
-- name    : continuous_trc_herglotz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:37:42.983136+00:00
-- url     : https://prove2.me/theorems/e567550e-4547-51cb-b30c-9f5bf451403c
-- title:
--   continuous trc herglotz: continuous trc herglotz
-- statement:
--   The continuous trc herglotz construction uses the continuous trc herglotz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2443-L2446
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2443-L2446

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_trc_herglotz (F : ℂ → ℂ) {U : Set ℂ} (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (a : CircFun) :
    Continuous (trc F (herglotzWave k a) r) := by sorry
