-- Prove2me | Theorems.hex_ec.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_classLattice_eq_203cb9b62e49
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_classLattice_eq_203cb9b62e49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:25.070578+00:00
-- url     : https://prove2.me/theorems/ec6a8971-6e92-50be-ba07-70f8a12c8fd3
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists class Lattice eq 203cb9b62e49: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists class Lattice eq 203cb9b62e49
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists class Lattice eq 203cb9b62e49 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean exists class Lattice eq 203cb9b62e49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L117-L124

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_classLattice_eq_203cb9b62e49 (S : PrimeDiscriminant K) (σ : K →+* ℂ) (C : ClassGroup (𝓞 K)) :
    ∃ (τ : ℍ) (c : ℂ), c ≠ 0 ∧ classLattice σ C = scaleLattice c (latticeOfTau τ).lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«exists_classLattice_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_exists_classLattice_eq_203cb9b62e49
