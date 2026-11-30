-- Prove2me | Theorems.hex_f5.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_div_pow_mem_adjoin
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.div_pow_mem_adjoin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:54.564395+00:00
-- url     : https://prove2.me/theorems/f5c03e67-7620-4e17-8f77-3a22d697d97b
-- title:
--   Cl Sch: div pow mem adjoin
-- statement:
--   The Cl Sch construction uses the div pow mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L221-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L221-L252

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.div_pow_mem_adjoin {c : κ} (hc : x c ≠ 0) (n : ℕ) {v : Ω} (hv : v ∈ coordSpan o x ^ n) :
    v / x c ^ n ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by sorry
