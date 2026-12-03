-- Prove2me | Theorems.hex_fa.hex_21.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:12.901514+00:00
-- url     : https://prove2.me/theorems/fa219d99-42e3-56a5-94fd-1079c1cc1c8c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum linear Independent real a9dd0ea745b8: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum linear Independent real a9dd0ea745b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum linear Independent real a9dd0ea745b8 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum linear Independent real a9dd0ea745b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L50-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L50-L118

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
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
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8 (A : HermDatum Em Ψ N j) {m : ℕ} {x : Fin m → Fin N → Em}
    (hx : LinearIndependent ℚ x) :
    LinearIndependent ℝ fun k (p : Ψ × Fin N) => A.emb p.1 (x k p.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«linearIndependent_real» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8
