-- Prove2me | Theorems.hex_fd.hex_63.Thm_AvramDividend_Classical_avram_b143_original_ae_true_ruinclipped_strict_interior_mixed_energy
-- name    : AvramDividend.Classical.avram_b143_original_ae_true_ruinclipped_strict_interior_mixed_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T23:21:35.810589+00:00
-- url     : https://prove2.me/theorems/fd63decd-0562-425f-9c62-0ac7ba2de9ea
-- title:
--   Original true ruin-clipped strict interior stopped Gaussian/negative-jump source mixed mesh energy under conull Poisson marked-count domination
-- statement:
--   For exact original finite-negative-activity spectrally negative Levy reserve, genuine ruin and upcross spatially clipped stopped clocks, and strict physical interior source mesh cells, the mixed Gaussian and negative physical mark square energy is L1 and obeys the original uniform compact source expectation bound. This extends the already Proved B73 physical true ruinclipped energy theorem by replacing the selected grid marked-cell domination for every sample path with the correct conull original Poisson source count domination. Proved B72 supplies the original strict pre-ruin and pre-upcross cell bounds, Proved B70 supplies finite physical stopped-grid duration square integrability, while B142 supplies original mixed Gaussian plus physical negative-mark source mesh energy under conull marked-count domination. This is a central source-corrected premise for original stopped Ito-Meyer localisation; all genuine terminal negative overshoot handling remains separate as in Proved B76. Publication waits for B142 Proved.
-- source:
--   Prepared B142 conull original preexit source mixed energy, Proved B72 physical ruinclipped source bounds and B70 original duration square L1.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_0b.hex_f8.Thm_AvramDividend_Classical_avram_b60_original_compact_jumpless_gaussian_jumpcell_square_split
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_bf.hex_a7.Thm_AvramDividend_Classical_avram_b142_original_ae_preexit_stopped_mixed_energy_from_source
import Theorems.hex_af.hex_9c.Thm_AvramDividend_Classical_avram_b72_original_true_ruinclock_strict_interior_source_envelope
import Theorems.hex_19.hex_88.Thm_AvramDividend_Classical_avram_b70_original_bounded_physical_duration_square_energy_integrable
import Theorems.hex_28.hex_d6.Thm_AvramDividend_Classical_avram_b74_original_true_stopping_grid_mixed_source_duration_measurable
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_b143_original_ae_true_ruinclipped_strict_interior_mixed_energy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (x : ℝ) (hx : 0 < x) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (n : ℕ) (ρ : Ω → ℝ≥0)
    (hρbound : ∀ ω, ρ ω ≤ (n : ℝ≥0))
    (hρclip : ∀ ω, ρ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (κ : ℕ → Ω → ℝ≥0)
    (hκexact : ∀ k ω, κ k ω =
      (min (ρ ω : ℝ≥0∞)
        (twoSidedExitUpTime X ((k : ℝ) + 1) ω)).toNNReal)
    (k : ℕ) (S : Finset ℕ) (s t : ℕ → Ω → ℝ≥0)
    (V : ℕ → Ω → ℝ) (J : Ω → Finset ℕ)
    (d : ℝ)
    (hInterior : ∀ ω i, i ∈ S →
      s i ω ≤ t i ω ∧
      (t i ω : ℝ≥0∞) < (κ k ω : ℝ≥0∞))
    (hJsub : ∀ ω, J ω ⊆ S)
    (hJmeas : Measurable (fun ω : Ω => ((J ω).card : ℝ)))
    (hJdom : ∀ᵐ ω ∂P, ((J ω).card : ℝ) ≤
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 (n : ℝ≥0) ×ˢ Iio (0 : ℝ))).toReal)
    (hNoJump : ∀ ω i, i ∈ S → i ∉ J ω →
      X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c =
          V i ω + d * ((t i ω - s i ω : ℝ≥0) : ℝ))
    (hsStop : ∀ i ∈ S, IsStoppingTime 𝓕.rightCont
      (fun ω => (s i ω : WithTop ℝ≥0)))
    (htStop : ∀ i ∈ S, IsStoppingTime 𝓕.rightCont
      (fun ω => (t i ω : WithTop ℝ≥0)))
    (hGI : Integrable (fun ω => ∑ i ∈ S, (V i ω)^2) P) :
    let E : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2
    let G : Ω → ℝ := fun ω => ∑ i ∈ S, (V i ω)^2
    let D : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (((t i ω - s i ω : ℝ≥0) : ℝ))^2
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤
      2 * (∫ ω, G ω ∂P) + 2 * d^2 * (∫ ω, D ω ∂P) +
        (x + ((k : ℝ) + 1) + ((n : ℝ≥0) : ℝ) * |X.c|)^2 * (((n : ℝ≥0) : ℝ≥0∞) * X.ν (Iio (0 : ℝ))).toReal := by sorry
