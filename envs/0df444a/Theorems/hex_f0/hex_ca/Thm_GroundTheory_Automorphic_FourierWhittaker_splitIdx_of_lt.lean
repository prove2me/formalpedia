-- Prove2me | Theorems.hex_f0.hex_ca.Thm_GroundTheory_Automorphic_FourierWhittaker_splitIdx_of_lt
-- name    : GroundTheory.Automorphic.FourierWhittaker.splitIdx_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:58.582608+00:00
-- url     : https://prove2.me/theorems/f0ca08b4-3386-5ae8-8066-87f29a524812
-- title:
--   Fourier Whittaker: split Idx of lt
-- statement:
--   The Fourier Whittaker construction uses the split Idx of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L151-L154

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
variable {j : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.splitIdx_of_lt (hj : j ≤ n) (a : Fin n) (ha : a.val < j) :
    splitIdx hj a = Sum.inl ⟨a.val, ha⟩ := by sorry
