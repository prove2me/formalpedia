-- Prove2me | Theorems.hex_ed.hex_69.Thm_GlobalTheory_IntDvdAdele_valued_intCast_le_iff
-- name    : GlobalTheory.IntDvdAdele.valued_intCast_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:53:05.838162+00:00
-- url     : https://prove2.me/theorems/ed6980a7-3209-5e1f-9a82-21139e00710e
-- title:
--   Int Dvd Adele: valued int Cast le iff
-- statement:
--   The Int Dvd Adele construction uses the valued int Cast le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedIntCastLeIff.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedIntCastLeIff.lean#L11-L14

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedIntCastLeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.IntDvdAdele

theorem GlobalTheory.IntDvdAdele.valued_intCast_le_iff (v : HeightOneSpectrum ℤ) (r : ℤ) (k : ℕ) :
    Valued.v ((r : v.adicCompletion ℚ)) ≤ WithZero.exp (-(k : ℤ)) ↔ r ∈ v.asIdeal ^ k := by sorry
