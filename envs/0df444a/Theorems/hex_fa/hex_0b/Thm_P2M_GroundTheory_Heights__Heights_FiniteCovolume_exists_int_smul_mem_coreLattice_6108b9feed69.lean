-- Prove2me | Theorems.hex_fa.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:24.361094+00:00
-- url     : https://prove2.me/theorems/fa0b79ad-e52f-5139-86ef-887b915c1a95
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice 6108b9feed69: P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice 6108b9feed69
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice 6108b9feed69 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice 6108b9feed69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L372-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L372-L401

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
variable (H)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69 : ∃ N : ℤ, N ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x : ι → K ⊗[K] E), x ∈ adelicLattice b H g →
      (N : K) • x ∈ coreLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_int_smul_mem_coreLattice» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69
