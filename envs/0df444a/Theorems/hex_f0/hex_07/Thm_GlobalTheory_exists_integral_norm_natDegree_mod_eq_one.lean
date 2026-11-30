-- Prove2me | Theorems.hex_f0.hex_07.Thm_GlobalTheory_exists_integral_norm_natDegree_mod_eq_one
-- name    : GlobalTheory.exists_integral_norm_natDegree_mod_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:35.608138+00:00
-- url     : https://prove2.me/theorems/f007a888-a3c8-55b4-8ffb-67f82b4d1b9a
-- title:
--   Global Theory: exists integral norm nat Degree mod eq one
-- statement:
--   The Global Theory construction uses the exists integral norm nat Degree mod eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralNormNatDegreeModEqOne.lean#L12-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralNormNatDegreeModEqOne.lean#L12-L52

import Mathlib
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjective
import Definitions.hex_1e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenLangRatFunc
import Definitions.hex_c7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLang
import Definitions.hex_bf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralNormNatDegreeModEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_integral_norm_natDegree_mod_eq_one :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
      [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (N : ℕ), 1 ≤ N →
      ∃ f : FunctionField.ringOfIntegers k K, f ≠ 0 ∧ (Algebra.norm k[X] f).natDegree % N = 1 % N := by sorry
