-- Prove2me | Theorems.hex_f1.hex_24.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_smul_of_intertwining
-- name    : GroundTheory.Automorphic.SchurOrthogonality.exists_smul_of_intertwining
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:37.209801+00:00
-- url     : https://prove2.me/theorems/f1243ed3-3ce3-4752-a593-10e0dcf21d02
-- title:
--   Schur Orthogonality: exists smul of intertwining
-- statement:
--   The Schur Orthogonality construction uses the exists smul of intertwining property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L349-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L349-L358

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}

theorem GroundTheory.Automorphic.SchurOrthogonality.exists_smul_of_intertwining [SecondCountableTopology G] (hπ : IsAdmissible π)
    [π.IsIrreducible] (T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual π)))
    (hT : ∀ h v ψ, T (π h v) ψ = T v (contragredient π h⁻¹ ψ)) :
    ∃ c : ℂ, ∀ v ψ, T v ψ = c * (ψ : Module.Dual ℂ V) v := by sorry
