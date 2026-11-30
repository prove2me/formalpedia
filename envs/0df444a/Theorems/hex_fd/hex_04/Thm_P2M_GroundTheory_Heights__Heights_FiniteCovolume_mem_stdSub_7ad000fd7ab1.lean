-- Prove2me | Theorems.hex_fd.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_stdSub_7ad000fd7ab1
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_stdSub_7ad000fd7ab1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:46.543462+00:00
-- url     : https://prove2.me/theorems/fd045349-e526-543e-b5a3-524f6a89e1bc
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mem std Sub 7ad000fd7ab1: P2 M Ground Theory Heights  Heights Finite Covolume mem std Sub 7ad000fd7ab1
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mem std Sub 7ad000fd7ab1 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mem std Sub 7ad000fd7ab1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L35-L36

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_stdSub_7ad000fd7ab1 {x : ι → FinAdele K ⊗[K] E} :
    x ∈ stdSub ι b ↔ x ∈ stdLattice ι (FinAdele K) b (intAdeles K) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mem_stdSub» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_stdSub_7ad000fd7ab1
