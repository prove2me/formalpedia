-- Prove2me | Theorems.hex_e5.hex_d3.Thm_GroundTheory_Automorphic_neg_of_not_sqNorm_of_isReal
-- name    : GroundTheory.Automorphic.neg_of_not_sqNorm_of_isReal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:52:00.830158+00:00
-- url     : https://prove2.me/theorems/e5d3a909-8a3e-5e5b-aa59-a5064b8ed790
-- title:
--   Automorphic: neg of not sq Norm of is Real
-- statement:
--   The Automorphic construction uses the neg of not sq Norm of is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L54-L71

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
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
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
variable {K : Type*} [Field K] {v : InfinitePlace K}

theorem GroundTheory.Automorphic.neg_of_not_sqNorm_of_isReal (hv : v.IsReal) {d β : v.Completion} (hd : d ≠ 0)
    (h : ¬ SqNorm d β) :
    ringEquivRealOfIsReal hv d < 0 ∧ ringEquivRealOfIsReal hv β < 0 := by sorry
