-- Prove2me | Theorems.hex_ee.hex_03.Thm_Malliavin_inner_elementaryBrownianValue_eq_inner_elementaryPredictable_of_le
-- name    : Malliavin.inner_elementaryBrownianValue_eq_inner_elementaryPredictable_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:18:23.426913+00:00
-- url     : https://prove2.me/theorems/ee03dd91-ee82-44a2-bbaf-976140520f64
-- title:
--   Malliavin: inner elementary Brownian Value eq inner elementary Predictable of le
-- statement:
--   The cross-inner-product identity for chronologically disjoint constructed elementary
--   Brownian values.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/ElementaryIto.lean#L523-L534
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/ElementaryIto.lean#L523-L534

import Definitions.hex_39.hex_1c.Def_Malliavin_ClarkOcone
import Definitions.hex_cd.hex_86.Def_Malliavin_ElementaryIto
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [BorelSpace W]
    [SecondCountableTopology W] [IsGaussian P]

theorem Malliavin.inner_elementaryBrownianValue_eq_inner_elementaryPredictable_of_le
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›}
    (hnat : 𝓕 = Filtration.natural B hsm)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (Z : lpMeas ℝ ℝ (𝓕 a) 2 P) (Y : lpMeas ℝ ℝ (𝓕 c) 2 P) :
    inner ℝ (elementaryBrownianValue hB hsm hnat hab Z)
      (elementaryBrownianValue hB hsm hnat hcd Y) =
    inner ℝ (elementaryPredictable 𝓕 a b Z)
      (elementaryPredictable 𝓕 c d Y) := by sorry
