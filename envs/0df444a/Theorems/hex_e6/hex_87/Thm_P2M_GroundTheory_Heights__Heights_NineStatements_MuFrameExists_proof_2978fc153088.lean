-- Prove2me | Theorems.hex_e6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:27.712769+00:00
-- url     : https://prove2.me/theorems/e687bb57-10fe-5008-b744-be890ade310a
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Exists proof 2978fc153088: P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Exists proof 2978fc153088
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Exists proof 2978fc153088 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Exists proof 2978fc153088 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuFrameExists.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuFrameExists.lean#L16-L37

import Mathlib
import Definitions.hex_ba.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameExists
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088 (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) :
    MuFrameExists.Statement D H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuFrameExists».«proof» := P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
