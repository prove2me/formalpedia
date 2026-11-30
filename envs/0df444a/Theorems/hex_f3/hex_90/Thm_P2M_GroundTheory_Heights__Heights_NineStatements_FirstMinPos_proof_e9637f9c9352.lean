-- Prove2me | Theorems.hex_f3.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:19:17.405283+00:00
-- url     : https://prove2.me/theorems/f3902076-7c4f-502e-84d0-6b23b8f0112b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements First Min Pos proof e9637f9c9352: P2 M Ground Theory Heights  Heights Nine Statements First Min Pos proof e9637f9c9352
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements First Min Pos proof e9637f9c9352 construction uses the P2 M Ground Theory Heights  Heights Nine Statements First Min Pos proof e9637f9c9352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L87-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean#L87-L164

import Mathlib
import Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00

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
open GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352 (D : FullerData II Ψ K ι Ω E Em) : FirstMinPos.Statement D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FirstMinPos».«proof» := P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352
