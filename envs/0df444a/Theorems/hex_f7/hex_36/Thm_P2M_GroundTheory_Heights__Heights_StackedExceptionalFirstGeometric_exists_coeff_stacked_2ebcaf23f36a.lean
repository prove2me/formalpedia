-- Prove2me | Theorems.hex_f7.hex_36.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:54.911794+00:00
-- url     : https://prove2.me/theorems/f736d84d-f0c8-51f2-b58f-0d3ccbd8958f
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff stacked 2ebcaf23f36a: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff stacked
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff stacked 2ebcaf23f36a construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists coeff stacked 2ebcaf23f36a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L180-L188

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K))
    {φ : Fin i → K} (hφ : φ ∈ dualLattice F) :
    ∃ n : T → ℤ, ∑ s, (n s * a s) • (b' s : Fin i → K) = φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«exists_coeff_stacked» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a
