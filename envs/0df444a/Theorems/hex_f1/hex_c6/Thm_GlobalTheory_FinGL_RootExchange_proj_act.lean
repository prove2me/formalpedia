-- Prove2me | Theorems.hex_f1.hex_c6.Thm_GlobalTheory_FinGL_RootExchange_proj_act
-- name    : GlobalTheory.FinGL.RootExchange.proj_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:55.081128+00:00
-- url     : https://prove2.me/theorems/f1c62468-0aa3-56d3-8a4d-0c5ef4bc4574
-- title:
--   Root Exchange: proj act
-- statement:
--   The Root Exchange construction uses the proj act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L37-L46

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

theorem GlobalTheory.FinGL.RootExchange.proj_act (τ : Representation ℂ G V) (A : Subgroup G) [Fintype A] (χ : G → ℂ)
    (hχ : ∀ x ∈ A, ∀ y ∈ A, χ (x * y) = χ x * χ y) {g : G} (hg : g ∈ A) (v : V) :
    proj τ A χ (τ g v) = χ g • proj τ A χ v := by sorry
