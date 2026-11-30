-- Prove2me | Theorems.hex_fc.hex_bd.Thm_GlobalTheory_FinGL_RootExchange_proj_apply
-- name    : GlobalTheory.FinGL.RootExchange.proj_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:03:30.578568+00:00
-- url     : https://prove2.me/theorems/fcbd6757-d613-4d57-a873-0399882e4069
-- title:
--   Root Exchange: proj apply
-- statement:
--   The Root Exchange construction uses the proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L21-L23

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FinGL.RootExchange.proj_apply (τ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : G → ℂ) (v : V) :
    proj τ A χ v = ∑ a : A, χ (a : G)⁻¹ • τ a v := by sorry
