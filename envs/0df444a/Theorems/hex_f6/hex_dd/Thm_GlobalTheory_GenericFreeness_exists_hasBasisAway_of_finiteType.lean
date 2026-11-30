-- Prove2me | Theorems.hex_f6.hex_dd.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finiteType
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finiteType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:47:15.494697+00:00
-- url     : https://prove2.me/theorems/f6dd5907-4abd-4bb2-960f-89d5e5af3bc5
-- title:
--   Generic Freeness: exists has Basis Away of finite Type
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L399-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L399-L403

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
variable {R A}

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finiteType [IsNoetherianRing R] [Algebra.FiniteType R A]
    (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] : ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by sorry
