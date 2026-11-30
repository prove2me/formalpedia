-- Prove2me | Theorems.hex_e3.hex_6a.Thm_AvramDividend_Classical_avram_p4_g_isometry_original_finite_grid_from_physical_ordered_pairs
-- name    : AvramDividend.Classical.avram_p4_g_isometry_original_finite_grid_from_physical_ordered_pairs
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T19:14:59.443385+00:00
-- url     : https://prove2.me/theorems/e36a4271-2a98-4104-b21b-671f329a924c
-- title:
--   Original intrinsic finite-grid L2 isometry from physical chronological pair count intensity
-- statement:
--   On the same original process X and its intrinsic marked jump count, the genuine chronological ordered-pair count K has the source-exact pathwise factorial identity and exact expected physical pair intensity. Those facts supply factorial integrability and squared Lévy-rate; the accepted P2-E source compensator supplies ordinary-real first moments and accepted P4-G endpoint lemma supplies adapted prefixes, giving the finite-grid L2 isometry under genuine future-sigma independence.
-- source:
--   Original P4-G physical pair factorial integrability and original source first moment/automatic prefix L2 theorem. The pair intensity is explicitly required from the original X, not an abstract Poisson replacement.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_e3.hex_be.Thm_AvramDividend_Classical_avram_p4_g_isometry_original_factorial_from_physical_pair_lintegral
import Theorems.hex_56.hex_a7.Thm_AvramDividend_Classical_avram_p4_g_isometry_original_finite_grid_factorial_future_auto_first_mean

open MeasureTheory Set AvramDividend.Classical ProbabilityTheory
open scoped NNReal ENNReal Nat BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_p4_g_isometry_original_finite_grid_from_physical_ordered_pairs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (grid : ℕ → ℝ≥0) (hGrid : ∀ i, grid i ≤ grid (i + 1))
    (ε : ℝ) (hε : 0 < ε) (B : ℕ → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hBand : ∀ i, B i ⊆ Ioo (-1 : ℝ) (-ε))
    (hν : ∀ i, X.ν (B i) < ⊤)
    (N : ℕ → Ω → ℝ≥0∞)
    (hActual : ∀ i, N i = fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc (grid i) (grid (i + 1)) ×ˢ B i))
    (r : ℕ → ℝ)
    (hRate : ∀ i, r i =
      (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) * X.ν (B i)).toReal)
    (H D : ℕ → Ω → ℝ)
    (hD : ∀ i ω, D i ω = H i ω * ((N i ω).toReal - r i))
    (hH : ∀ i, StronglyMeasurable[𝓕 (grid i)] (H i))
    (hHInf : ∀ i, MemLp (H i) ⊤ P)
    (hCountEndpoint : ∀ i, StronglyMeasurable[𝓕 (grid (i + 1))]
      (fun ω => (N i ω).toReal))
    (K : ℕ → Ω → ℝ≥0∞)
    (hKMeas : ∀ i, Measurable (K i))
    (hPhysicalPair : ∀ i ω,
      (N i ω).toReal * ((N i ω).toReal - 1) = 2 * (K i ω).toReal)
    (hPairMean : ∀ i,
      (∫⁻ ω, K i ω ∂P) = ENNReal.ofReal
        (((((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
          X.ν (B i)).toReal) ^ 2 / 2))
    (mFuture : ℕ → MeasurableSpace Ω)
    (hFuture : ∀ i, mFuture i ≤ mΩ)
    (hSqMeas : ∀ i, StronglyMeasurable[mFuture i]
      (fun ω => ((N i ω).toReal - r i) ^ 2))
    (hIndependent : ∀ i, Indep (mFuture i) (𝓕 (grid i)) P)
    (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, D i ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range n, r i * ∫ ω, (H i ω) ^ 2 ∂P := by sorry
