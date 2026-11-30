-- Prove2me | Theorems.hex_ff.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_of_pow_mem_of_integrally_closed
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_of_pow_mem_of_integrally_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:05:51.97093+00:00
-- url     : https://prove2.me/theorems/ff5d58b0-d7fa-481c-9811-ed1d4456cc28
-- title:
--   Flat: mem of pow mem of integrally closed
-- statement:
--   The Flat construction uses the mem of pow mem of integrally closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralClosurePlaceRingsData.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralClosurePlaceRingsData.lean#L7-L12

import Mathlib
import Definitions.hex_e4.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsPowPrincipal
import Definitions.hex_55.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_of_pow_mem_of_integrally_closed {Ω : Type} [Field Ω] (R : Subring Ω)
    (hR : ∀ z : Ω, IsIntegral R z → z ∈ R) {z : Ω} {m : ℕ} (hm : 0 < m) (h : z ^ m ∈ R) :
    z ∈ R := by sorry
