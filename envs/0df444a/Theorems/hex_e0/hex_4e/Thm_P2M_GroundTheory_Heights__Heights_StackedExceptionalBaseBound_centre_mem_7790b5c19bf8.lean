-- Prove2me | Theorems.hex_e0.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalBaseBound_centre_mem_7790b5c19bf8
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalBaseBound_centre_mem_7790b5c19bf8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:29.530733+00:00
-- url     : https://prove2.me/theorems/e04e403c-fb98-5506-b6e4-a953bb87f221
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Base Bound centre mem 7790b5c19bf8: P2 M Ground Theory Heights  Heights Stacked Exceptional Base Bound centre mem 7790b5c19bf8
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Base Bound centre mem 7790b5c19bf8 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Base Bound centre mem 7790b5c19bf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcBaseLe.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcBaseLe.lean#L15-L28

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_0b.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcBaseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalBaseBound
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalBaseBound_centre_mem_7790b5c19bf8 {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {k : Type} [Field k] {α : T → k}
    {M : T → Fin i → k} (hres : IsExcResidueData b b' α M) (t : T) :
    C (a t) * graphFirst t ∈ linPrime α M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalBaseBound».«centre_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalBaseBound_centre_mem_7790b5c19bf8
