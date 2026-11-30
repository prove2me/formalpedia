-- Prove2me | Theorems.hex_fd.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_instance_976f1c1ca582
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_instance_976f1c1ca582
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:29:02.482533+00:00
-- url     : https://prove2.me/theorems/fda7c98e-3503-56b5-a700-8fdebb9ccb69
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller instance 976f1c1ca582: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller instance 976f1c1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller instance 976f1c1ca582 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic line Fuller instance 976f1c1ca582 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L323-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L323-L326

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_instance_976f1c1ca582 :
    LineFuller.lineFullerZero.herm.IsIso (LineFuller.lineFullerZero.herm.shortSpan
      (LineFuller.lineFullerZero.per (fun _ => 1)) (Real.sqrt 1)⁻¹) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«lineFuller_instance» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_instance_976f1c1ca582
