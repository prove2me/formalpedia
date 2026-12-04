-- Prove2me | Theorems.hex_f6.hex_29.Thm_GlobalTheory_specializes_of_locRing_le
-- name    : GlobalTheory.specializes_of_locRing_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:36.475592+00:00
-- url     : https://prove2.me/theorems/f6292284-6e0a-5be2-bbef-d8ce7e3b575d
-- title:
--   Global Theory: specializes of loc Ring le
-- statement:
--   The Global Theory construction uses the specializes of loc Ring le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializesOfPointLocalRingLeSeparated.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializesOfPointLocalRingLeSeparated.lean#L13-L56

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializesOfPointLocalRingLeSeparated
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory

theorem GlobalTheory.specializes_of_locRing_le (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated] (x z : X)
    (h : locRing x ≤ locRing z) : z ⤳ x := by sorry
