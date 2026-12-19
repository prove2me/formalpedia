-- Prove2me | Theorems.hex_f7.hex_f3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isZKFinite_of_summand
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_isZKFinite_of_summand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:26:14.998625+00:00
-- url     : https://prove2.me/theorems/f7f3fe95-d7a9-537e-871f-5d98ca01f865
-- title:
--   Cuspidal Spectrum: exists is ZKFinite of summand
-- statement:
--   The Cuspidal Spectrum construction uses the exists is ZKFinite of summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L74-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L74-L312

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
set_option maxHeartbeats 4000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_isZKFinite_of_summand (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) :
    ∃ e ∈ V, e ≠ 0 ∧ IsZKFinite μ e := by sorry
