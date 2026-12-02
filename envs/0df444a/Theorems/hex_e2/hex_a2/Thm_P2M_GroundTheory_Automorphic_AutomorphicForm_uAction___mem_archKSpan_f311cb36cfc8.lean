-- Prove2me | Theorems.hex_e2.hex_a2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___mem_archKSpan_f311cb36cfc8
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___mem_archKSpan_f311cb36cfc8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:38.46815+00:00
-- url     : https://prove2.me/theorems/e2a21134-92d8-5bb7-b081-e373aa25eb1e
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form u Action   mem arch KSpan f311cb36cfc8: P2 M Ground Theory Automorphic Automorphic Form u Action   mem arch KSpan f311cb36cfc8
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form u Action   mem arch KSpan f311cb36cfc8 construction uses the P2 M Ground Theory Automorphic Automorphic Form u Action   mem arch KSpan f311cb36cfc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L173-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L173-L196

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___mem_archKSpan_f311cb36cfc8 (hK : IsKFinite (φ : AdelicGLn.AdelicGL K n → ℂ))
    (X : (isExpLieAlgebra K n).lieSubalgebra)
    (hX : ∀ t : ℝ, (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie X) ∈ archCompact K n)
    {ψ : archSmooth K n} (hψ : ψ ∈ archKSpan φ) :
    uAction (UniversalEnvelopingAlgebra.ι ℝ X) ψ ∈ archKSpan φ := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«uAction_ι_mem_archKSpan» := P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___mem_archKSpan_f311cb36cfc8
