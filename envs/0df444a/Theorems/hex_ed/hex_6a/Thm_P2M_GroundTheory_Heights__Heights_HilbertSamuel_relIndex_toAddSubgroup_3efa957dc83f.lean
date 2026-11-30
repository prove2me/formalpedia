-- Prove2me | Theorems.hex_ed.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_toAddSubgroup_3efa957dc83f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_toAddSubgroup_3efa957dc83f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:11.289133+00:00
-- url     : https://prove2.me/theorems/ed6a1183-9be1-55fb-a196-6a6a99d8e4bb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index to Add Subgroup 3efa957dc83f: P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index to Add Subgroup 3efa957dc83f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index to Add Subgroup 3efa957dc83f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel rel Index to Add Subgroup 3efa957dc83f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L115-L116

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance 2000] lexDecEq
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_toAddSubgroup_3efa957dc83f {V : Type*} [AddCommGroup V] (A B : Submodule ℤ V) :
    A.toAddSubgroup.relIndex B.toAddSubgroup = Nat.card (B ⧸ A.comap B.subtype) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«relIndex_toAddSubgroup» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_relIndex_toAddSubgroup_3efa957dc83f
