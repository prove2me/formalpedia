-- Prove2me | Theorems.hex_f8.hex_72.Thm_GroundTheory_Automorphic_Whittaker_exists_open_chi_trivial
-- name    : GroundTheory.Automorphic.Whittaker.exists_open_chi_trivial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:41:31.165791+00:00
-- url     : https://prove2.me/theorems/f87206f1-97fa-43ec-9ae3-f6995d42565b
-- title:
--   Whittaker: exists open chi trivial
-- statement:
--   The Whittaker construction uses the exists open chi trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerDistribution.lean#L238-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerDistribution.lean#L238-L244

import Mathlib
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_18.hex_58.Def_GroundTheory_AutomorphicForms_WhittakerCells
import Definitions.hex_10.hex_fd.Def_GroundTheory_AutomorphicForms_WhittakerRelevance
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Topology MulAction Matrix DoubleCoset ValuativeRel
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] {n : ℕ}
attribute [local instance] biAction
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
attribute [local instance] totallyDisconnectedSpace_localField
attribute [local instance] continuousSMul_biAction
variable (ψ₀ : AddChar F ℂ)

theorem GroundTheory.Automorphic.Whittaker.exists_open_chi_trivial (hψ : Continuous ψ₀) :
    ∃ L : Subgroup (NN F n), IsOpen (L : Set (NN F n)) ∧ ∀ l ∈ L, chi ψ₀ l = 1 := by sorry
