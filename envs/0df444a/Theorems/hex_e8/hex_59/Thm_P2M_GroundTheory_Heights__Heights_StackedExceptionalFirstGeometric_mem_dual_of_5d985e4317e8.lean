-- Prove2me | Theorems.hex_e8.hex_59.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:57.880281+00:00
-- url     : https://prove2.me/theorems/e859855b-e5f4-5063-9925-f59323eba452
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual of 5d985e4317e8: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual of 5d985e4317e8
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual of 5d985e4317e8 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual of 5d985e4317e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L36-L45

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8 {F F' : HermLattice K i} (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {ψ : Fin i → K} (hψ : ψ ∈ dualLattice F')
    (hψy : ψ ⬝ᵥ y ∈ (algebraMap (𝓞 K) K).range) : ψ ∈ dualLattice F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«mem_dual_of» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8
