-- Prove2me | Theorems.hex_e6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:58.04413+00:00
-- url     : https://prove2.me/theorems/e658ded1-d0a7-5edd-a3cb-f553a5803b77
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Integral vec Coords of mem adelic Lattice one 10358c7804a2: P2 M Ground Theory Heights  Heights Finite Covolume is Integral vec Coords of mem ade
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Integral vec Coords of mem adelic Lattice one 10358c7804a2 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Integral vec Coords of mem adelic Lattice one 10358c7804a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L164-L170

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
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
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable {H : Matrix ι ι E}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2 {x : ι → K ⊗[K] E}
    (hx : x ∈ adelicLattice b H 1) (a : ι × κ) : IsIntegral ℤ (vecCoords K b x a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isIntegral_vecCoords_of_mem_adelicLattice_one» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2
