-- Prove2me | Theorems.hex_e6.hex_7a.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_mk
-- name    : GroundTheory.Automorphic.SchurOrthogonality.apply_out_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:49.527307+00:00
-- url     : https://prove2.me/theorems/e67a9008-1abd-42c1-a018-28721f74327b
-- title:
--   Schur Orthogonality: apply out mk
-- statement:
--   The Schur Orthogonality construction uses the apply out mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L21-L25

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
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}

theorem GroundTheory.Automorphic.SchurOrthogonality.apply_out_mk (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (g : G) :
    F (QuotientGroup.mk g : G ⧸ Z).out = F g := by sorry
