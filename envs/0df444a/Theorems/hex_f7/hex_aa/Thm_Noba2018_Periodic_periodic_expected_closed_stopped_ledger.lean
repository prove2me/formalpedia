-- Prove2me | Theorems.hex_f7.hex_aa.Thm_Noba2018_Periodic_periodic_expected_closed_stopped_ledger
-- name    : Noba2018.Periodic.periodic_expected_closed_stopped_ledger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:53:51.421488+00:00
-- url     : https://prove2.me/theorems/f7aab31e-4d93-50b7-a70d-e14d04adf0f4
-- title:
--   Periodic expected closed stopped ledger
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_aa.hex_13.Thm_Noba2018_Periodic_right_mesh_terminal_integral_tendsto
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Theorems.hex_06.hex_32.Thm_Noba2018_Periodic_expected_actual_stopped_source_mesh_tendsto
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem measurable_right_mesh_index {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hCover : ∀ ω, ∃ i, θ ω ≤ u i) :
    Measurable (fun ω => rightMeshIndex u (θ ω) (hCover ω)) := by
  apply measurable_of_Iic
  intro i
  have E : (fun ω => rightMeshIndex u (θ ω) (hCover ω)) ⁻¹' Iic i = θ ⁻¹' Iic (u i) := by
    ext ω
    change rightMeshIndex u (θ ω) (hCover ω) ≤ i ↔ θ ω ≤ u i
    exact ⟨fun h => (rightMeshIndex_spec _ _ _).trans (hu h), rightMeshIndex_le _ _ _⟩
  rw [E]
  exact hθ measurableSet_Iic

private theorem periodic_discounted_three_term_grid
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω)
    (u : ℕ → ℝ≥0) (hu : u 0 = 0) (n : ℕ) :
    let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
    let U := fun t => reserve L x T a t ω
    let V := fun i => U (u i) + L.X (u (i+1)) ω - L.X (u i) ω
    E (u n) * f (U (u n)) = f x + ∑ i ∈ Finset.range n,
      ((E (u (i+1))*f (V i)-E (u i)*f (U (u i))) +
        E (u (i+1))*(f (U (u (i+1)))-f (V i))) := by
  dsimp only
  have hp (i : ℕ) : 0 < T i ω := (hT.2.2.1 ω).1.trans_le
    ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le i))
  have hU₀ : reserve L x T a 0 ω = x := by
    simp only [reserve,riskProcess,L.X_zero,add_zero,paid,
      if_neg (not_le_of_gt (hp _)),tsum_zero,sub_zero]
  let g := fun k => Real.exp (-q*((u k : ℝ≥0) : ℝ))*f (reserve L x T a (u k) ω)
  have he (i : ℕ) :
      Real.exp (-q*((u (i+1) : ℝ≥0) : ℝ))*
          f (reserve L x T a (u i) ω+L.X (u (i+1)) ω-L.X (u i) ω) -
        Real.exp (-q*((u i : ℝ≥0) : ℝ))*f (reserve L x T a (u i) ω) +
        Real.exp (-q*((u (i+1) : ℝ≥0) : ℝ))*
          (f (reserve L x T a (u (i+1)) ω) -
            f (reserve L x T a (u i) ω+L.X (u (i+1)) ω-L.X (u i) ω)) =
        g (i+1)-g i := by
    unfold g
    ring
  simp_rw [he]
  change g n = f x + ∑ i ∈ Finset.range n, (g (i+1)-g i)
  rw [Finset.sum_range_sub]
  have hg0 : g 0 = f x := by simp [g,hu,hU₀]
  rw [hg0]
  ring

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.periodic_expected_closed_stopped_ledger {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (hq : 0 ≤ q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : Adapted 𝓕 (paid T a))
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0) (hθ : Measurable θ) (hθH : ∀ ω, θ ω ≤ H)
    (R : ℝ) (w G : ℝ → ℝ) (hw : Continuous w)
    (M : ℝ) (hM : ∀ z, ‖w z‖ ≤ M)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hBand : ∀ ω s, s < θ ω → reserve L x T a s ω ∈ Icc 0 R)
    (V : ℝ≥0 → Ω → ℝ)
    (hV : ∀ ω t, 0 < t → Tendsto (reserve L x T a · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (hActive : ∀ s, MeasurableSet[𝓕 s] {ω | s < θ ω})
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*h) * (∫ η, w (z+L.X h.toNNReal η) ∂P) -
        w z - h*G z| ≤ h*ε) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let U := reserve L x T a
    let Z := fun n ω => Real.exp (-q*(T n ω : ℝ)) *
      (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
    (∫ ω, Real.exp (-q*(θ ω : ℝ))*w (U (θ ω) ω) ∂P) =
      w x + (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P)) +
      (∫ ω, ∑ j ∈ Finset.range (count T (θ ω) ω), Z j ω ∂P) := by sorry
