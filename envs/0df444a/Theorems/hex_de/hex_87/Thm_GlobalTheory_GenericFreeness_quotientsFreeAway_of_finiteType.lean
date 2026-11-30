-- Prove2me | Theorems.hex_de.hex_87.Thm_GlobalTheory_GenericFreeness_quotientsFreeAway_of_finiteType
-- name    : GlobalTheory.GenericFreeness.quotientsFreeAway_of_finiteType
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:40:50.340754+00:00
-- url     : https://prove2.me/theorems/de877971-3216-58ba-aaf9-449fc166bdcf
-- title:
--   Generic Freeness: quotients Free Away of finite Type
-- statement:
--   The Generic Freeness construction uses the quotients Free Away of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L347-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L347-L391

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

theorem GlobalTheory.GenericFreeness.quotientsFreeAway_of_finiteType [IsNoetherianRing A]
    (H : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      [Module.Finite A M], ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤)
    (T : Type u) [CommRing T] [Algebra A T] [hT : Algebra.FiniteType A T] :
    QuotientsFreeAway.{_, v} R A T := by sorry
