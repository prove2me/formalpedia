-- Prove2me | Theorems.hex_df.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_upper_5437ede51265
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_upper_5437ede51265
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:12:43.718286+00:00
-- url     : https://prove2.me/theorems/df1367b5-d970-5b5a-a566-76101a4993b4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich upper 5437ede51265: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich upper 5437ede51265
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich upper 5437ede51265 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich upper 5437ede51265 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichUpper.lean#L116-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichUpper.lean#L116-L219

import Mathlib
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_upper_5437ede51265 {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m)
    (hint : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b → ∀ i j,
      Integrable (fun z => starRingEnd ℂ (secFun (b i) z) * secFun (b j) z * (wgt m n z : ℂ)) μ)
    (hpd : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      (bGram μ (fun k => secFun (b k)) (wgt m n)).PosDef)
    (hsup : ∃ K : ℝ, ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), 1 ≤ n → IsSecBasis x n b →
      ∀ (c : Fin r → ℂ), ∀ z ∈ pts (coordIdeal ℤ x),
        ‖∑ k, c k * secFun (b k) z‖ ^ 2 * wgt m n z ≤
          K * (n : ℝ) ^ D * bNormSq μ (fun k => secFun (b k)) (wgt m n) c) :
    ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      -(1 / 2) * Real.log (bGram μ (fun j => secFun (b j)) (wgt m n)).det.re ≤
        (projDeg x e : ℝ) * chiP D (n + k) + C * (n : ℝ) ^ D * Real.log (n + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSandwich».«upper» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_upper_5437ede51265
