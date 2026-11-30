-- Prove2me | Theorems.hex_e8.hex_20.Thm_GlobalTheory_FracAlgDedekind_exists_finite_inj_polynomial
-- name    : GlobalTheory.FracAlgDedekind.exists_finite_inj_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:06.525832+00:00
-- url     : https://prove2.me/theorems/e8202530-4b38-543d-937a-8505be560635
-- title:
--   Frac Alg Dedekind: exists finite inj polynomial
-- statement:
--   The Frac Alg Dedekind construction uses the exists finite inj polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L25-L52

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FracAlgDedekind
open Order

theorem GlobalTheory.FracAlgDedekind.exists_finite_inj_polynomial (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (hB : ¬ IsField B) :
    ∃ f : Polynomial k →+* B, Function.Injective f ∧ f.Finite := by sorry
