-- Prove2me | Theorems.hex_e3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:20.836406+00:00
-- url     : https://prove2.me/theorems/e334063f-da58-4dc0-9f2b-8272b8dcbc8e
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous arch Reindex Back b0487755b57c: P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous arch Reindex Back b0487755
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous arch Reindex Back b0487755b57c construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex continuous arch Reindex Back b0487755b57c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L89-L92

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
variable [NumberField E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ) :
    Continuous (archReindexBack h v e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«continuous_archReindexBack» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c
