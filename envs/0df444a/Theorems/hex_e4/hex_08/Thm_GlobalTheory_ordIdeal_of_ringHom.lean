-- Prove2me | Theorems.hex_e4.hex_08.Thm_GlobalTheory_ordIdeal_of_ringHom
-- name    : GlobalTheory.ordIdeal_of_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:24.206544+00:00
-- url     : https://prove2.me/theorems/e408da09-d282-4794-b328-6438f1ab06da
-- title:
--   Global Theory: ord Ideal of ring Hom
-- statement:
--   The Global Theory construction uses the ord Ideal of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemPowHeightOneIdealIffDvdEmbedding.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemPowHeightOneIdealIffDvdEmbedding.lean#L9-L48

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_1c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemPowHeightOneIdealIffDvdEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open GlobalTheory

theorem GlobalTheory.ordIdeal_of_ringHom {R W : Type} [CommRing R] [IsDedekindDomain R]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (P : HeightOneSpectrum R) (p : W) (hp : Irreducible p) (f : R →+* W)
    (hP : ∀ x : R, x ∈ P.asIdeal ↔ p ∣ f x)
    (hd : ∀ (y : W) (n : ℕ), ∃ (x : R) (z : W), f x = y + p ^ n * z)
    (x : R) (k : ℕ) : x ∈ P.asIdeal ^ k ↔ p ^ k ∣ f x := by sorry
