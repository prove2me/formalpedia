-- Prove2me | Theorems.hex_ea.hex_1e.Thm_Noba2018_Periodic_Bridges_classicalFrozenTerminalExcessTendstoZero
-- name    : Noba2018.Periodic.Bridges.classicalFrozenTerminalExcessTendstoZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:59:26.899853+00:00
-- url     : https://prove2.me/theorems/ea1e8dae-32da-5101-837d-132ef344d7f7
-- title:
--   ClassicalFrozenTerminalExcessTendstoZero
-- statement:
--   Identify the charged Stieltjes payments on the stopped interval and control the final mesh cell without paying a forbidden ruin atom.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenPaid (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

/-- At positive ruin the payable cumulative mass has no jump: its value on
the left converges to the actual left-continuous strategy evaluated there,
not to the right-limit strategy which would include a forbidden atom. -/
private theorem classicalRightLimitTendstoPrepayment
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by
  have hleft : Tendsto (fun s : ℝ≥0 => D s ω) (𝓝[<] t) (𝓝 (D t ω)) :=
    (hD.2.2.1 ω t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(tendsto_order.1 hleft).1 l hl] with s hs
    exact hs.trans_le (at_le_rightLimit D hD ω s)
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rightLimit_le_later D hD ω hs).trans_lt hu

/-- The only potentially unfavorable cell in a funded classical mesh is
the one straddling the localization clock. At strict survival the limiting
last payment is funded; at positive ruin its frozen increment tends to zero.
Thus the positive excess of the actual last cash-and-correction vanishes. -/

theorem Noba2018.Periodic.Bridges.classicalFrozenTerminalExcessTendstoZero (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q : ℝ) (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (hR : x + δ + X.X θ ω ≤ R)
    (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop (𝓝[<] θ))
    (hb : Tendsto b atTop (𝓝[Ici θ] θ))
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z) :
    let A := classicalFrozenPaid X D x ω θ
    Tendsto (fun m => max 0
      (Real.exp (-(q * (b m : ℝ))) *
        (A (b m) - A (a m) +
          (w (x + δ + X.X (b m) ω - A (b m)) -
           w (x + δ + X.X (b m) ω - A (a m)))))) atTop (𝓝 0) := by sorry
