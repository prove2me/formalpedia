-- Prove2me | Theorems.hex_ea.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_eq_f2d29bcb87f8
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_eq_f2d29bcb87f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.954435+00:00
-- url     : https://prove2.me/theorems/ea653f55-4e99-5dd4-88fb-ebb473596b83
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner eq f2d29bcb87f8: P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner eq f2d29bcb87f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner eq f2d29bcb87f8 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner eq f2d29bcb87f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L181-L194

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_eq_f2d29bcb87f8 {K : Type} [Field K] [NumberField K] {N : ℕ} (n : ℕ) {ρ : 𝓞 K →+* ℂ}
    (x : (self (𝓞 K) N).complexPoints ρ) (s t : (self (𝓞 K) N).Fibre (twistN (𝓞 K) N n) x) :
    fsFibreInner n x s t = starRingEnd ℂ (fsFrameCoord n ρ x s) * fsFrameCoord n ρ x t *
      (((‖x.1.rep (CP.chartIndex x.1)‖ ^ n / norm2 x.1.rep ^ n) ^ 2 : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«fsFibreInner_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_eq_f2d29bcb87f8
