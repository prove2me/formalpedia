-- Prove2me | Theorems.hex_fe.hex_3e.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical_iff_leviEquivPi
-- name    : GroundTheory.Automorphic.Parabolic.mem_unipotentRadical_iff_leviEquivPi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:04.63399+00:00
-- url     : https://prove2.me/theorems/fe3ec94d-076a-598e-ad7e-98974e94f66a
-- title:
--   Parabolic: mem unipotent Radical iff levi Equiv Pi
-- statement:
--   The Parabolic construction uses the mem unipotent Radical iff levi Equiv Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L297-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L297-L335

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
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
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}

theorem GroundTheory.Automorphic.Parabolic.mem_unipotentRadical_iff_leviEquivPi {α' : Type*} [LinearOrder α'] (γ : Fin n → α')
    (m : levi F n β) :
    (m : GL (Fin n) F) ∈ unipotentRadical F n γ ↔
      ∀ a, leviEquivPi F β m a ∈ unipotentRadical F (blockSize β a) (restrictFun β γ a) := by sorry
