-- Prove2me | Theorems.hex_ff.hex_0a.Thm_GroundTheory_Automorphic_RestrictedTensor_genQuotMk_injective
-- name    : GroundTheory.Automorphic.RestrictedTensor.genQuotMk_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:42:29.087504+00:00
-- url     : https://prove2.me/theorems/ff0a3ee8-9185-458b-86a0-06f321b4e522
-- title:
--   Restricted Tensor: gen Quot Mk injective
-- statement:
--   The Restricted Tensor construction uses the gen Quot Mk injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/LocalComponent.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/LocalComponent.lean#L115-L128

import Mathlib
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
import Definitions.hex_ed.hex_c6.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_LocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L V}
variable (hσ : IsSmooth σ) {K : Subgroup L} (hKc : IsCompact (K : Set L))
  (hKo : IsOpen (K : Set L)) (N : Submodule ℂ V)
variable {N}
variable (hNK : N ≤ fixedVectors σ K)
  (hNst : ∀ g, ∀ n ∈ N, (fixedProj σ hσ hKc hKo (σ g n) : V) ∈ N)
include hNK

theorem GroundTheory.Automorphic.RestrictedTensor.genQuotMk_injective : Function.Injective (genQuotMk hσ hKc hKo N) := by sorry
