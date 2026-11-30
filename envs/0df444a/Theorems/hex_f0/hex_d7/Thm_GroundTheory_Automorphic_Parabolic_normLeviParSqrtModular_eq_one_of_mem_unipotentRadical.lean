-- Prove2me | Theorems.hex_f0.hex_d7.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one_of_mem_unipotentRadical
-- name    : GroundTheory.Automorphic.Parabolic.normLeviParSqrtModular_eq_one_of_mem_unipotentRadical
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:05.160766+00:00
-- url     : https://prove2.me/theorems/f0d72d38-ba63-5b0d-9588-ca2903285b76
-- title:
--   Parabolic: norm Levi Par Sqrt Modular eq one of mem unipotent Radical
-- statement:
--   The Parabolic construction uses the norm Levi Par Sqrt Modular eq one of mem unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L20-L35

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.normLeviParSqrtModular_eq_one_of_mem_unipotentRadical {γ δ' : Fin n → ℕ}
    (u : leviPar F n γ δ') (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n δ') :
    normLeviParSqrtModular F γ δ' u = 1 := by sorry
