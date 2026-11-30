-- Prove2me | Theorems.hex_f1.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical_of_mem
-- name    : GroundTheory.Automorphic.Parabolic.conj_mem_unipotentRadical_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:07.551129+00:00
-- url     : https://prove2.me/theorems/f1fb5bf3-8c35-5ec3-a482-916ce593f30c
-- title:
--   Parabolic: conj mem unipotent Radical of mem
-- statement:
--   The Parabolic construction uses the conj mem unipotent Radical of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L40-L47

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
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.conj_mem_unipotentRadical_of_mem {g : GL (Fin n) F}
    (hg : g ∈ unipotentRadical F n (β ∘ w)) :
    permGL F w * g * (permGL F w)⁻¹ ∈ unipotentRadical F n β := by sorry
