-- Prove2me | Theorems.hex_ff.hex_84.Thm_GlobalTheory_CodimDual_exact_exponent
-- name    : GlobalTheory.CodimDual.exact_exponent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:26.749279+00:00
-- url     : https://prove2.me/theorems/ff84d00d-c309-5498-bdca-550173b2ea17
-- title:
--   Codim Dual: exact exponent
-- statement:
--   The Codim Dual construction uses the exact exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L29-L38

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual

theorem GlobalTheory.CodimDual.exact_exponent {B : Type} [CommRing B] [IsDedekindDomain B] (Q : Ideal B) [hQ : Q.IsPrime] (h0 : Q ≠ ⊥)
    (s : B) (hsQ : s ∈ Q) (hs : ∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) (e : ℕ) (x a r : B)
    (ha : a ∉ Q) (hr : r ∉ Q) (h : r * x = a * s ^ e) : x ∈ Q ^ e ∧ x ∉ Q ^ (e + 1) := by sorry
