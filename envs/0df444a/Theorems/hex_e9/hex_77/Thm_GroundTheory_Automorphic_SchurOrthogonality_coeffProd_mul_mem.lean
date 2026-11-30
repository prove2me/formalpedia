-- Prove2me | Theorems.hex_e9.hex_77.Thm_GroundTheory_Automorphic_SchurOrthogonality_coeffProd_mul_mem
-- name    : GroundTheory.Automorphic.SchurOrthogonality.coeffProd_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:14.408777+00:00
-- url     : https://prove2.me/theorems/e9779fe3-fc19-5855-bdbd-7ee432ce0354
-- title:
--   Schur Orthogonality: coeff Prod mul mem
-- statement:
--   The Schur Orthogonality construction uses the coeff Prod mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L128-L138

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
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν}

theorem GroundTheory.Automorphic.SchurOrthogonality.coeffProd_mul_mem {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (hc : SameCentralCharacter Z π σ) (v : V) (φ : Module.Dual ℂ V) (w : W)
    (ψ : Module.Dual ℂ W) : ∀ g, ∀ z ∈ Z, coeffProd π σ v φ w ψ (g * z) = coeffProd π σ v φ w ψ g := by sorry
