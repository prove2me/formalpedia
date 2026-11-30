-- Prove2me | Theorems.hex_fc.hex_fc.Thm_GlobalTheory_PlaceLocalRing_exists_unit_mul_zpow
-- name    : GlobalTheory.PlaceLocalRing.exists_unit_mul_zpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:16:03.369478+00:00
-- url     : https://prove2.me/theorems/fcfc753b-8e5d-58d9-b396-216733ae711c
-- title:
--   Place Local Ring: exists unit mul zpow
-- statement:
--   The Place Local Ring construction uses the exists unit mul zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationBoundOverDvr.lean#L23-L36

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.PlaceLocalRing
variable {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {O : Type} [CommRing O] {β : O →+* K}

theorem GlobalTheory.PlaceLocalRing.exists_unit_mul_zpow (hinj : Function.Injective β) (hr : ∀ x : K, x ∈ Set.range β ↔ la.valuation K x ≤ 1)
    {p : K} (hp : la.valuation K p = WithZero.exp (-1 : ℤ)) {x : K} (hx : x ≠ 0) :
    ∃ u : Oˣ, x = β u * p ^ vLa la x := by sorry
