-- Prove2me | Theorems.hex_f2.hex_d7.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_scale_renewal
-- name    : LoeffenRenaud2010.Bridges.actual_finite_activity_scale_renewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:34.287862+00:00
-- url     : https://prove2.me/theorems/f2d7897b-6697-5cfa-befa-8a4ff7f6a2bf
-- title:
--   The genuine finite-activity scale function equals its renewal series
-- statement:
--   The exact scale transform and the convergent geometric renewal transform agree at large Laplace parameters. Continuity extends their equality to zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_activity_scale_renewal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (hc : 0 < X.drift)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    ∀ x ≥ (0 : ℝ), X.drift * W x =
      ∑' n : ℕ, LoeffenRenaud2010.renewalPower
        (fun y => (q + LoeffenRenaud2010.jumpTail X.ν y)/X.drift) n x := by
  sorry
