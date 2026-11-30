-- Prove2me | Theorems.hex_ee.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:49:12.986478+00:00
-- url     : https://prove2.me/theorems/ee143a8a-5c4a-5c7b-8b6d-d7c5eeb79b2b
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex inv Apply reindex 581a33a6f918: P2 M Ground Theory Heights  Heights Finite Covolume Reindex inv Apply reindex 581a33a6f918
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex inv Apply reindex 581a33a6f918 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex inv Apply reindex 581a33a6f918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L94-L101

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918 {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ)
    (g : archUnitary h v) (y : InfinitePlace E → ι → ℂ) :
    invApply (archReindex h v e g) (fun w => y w ∘ e.symm) = fun w => invApply g y w ∘ e.symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«invApply_reindex» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918
