-- Prove2me | Theorems.hex_de.hex_8e.Thm_GlobalTheory_NefFibPrime_isClosedImmersion_spMap_zmod
-- name    : GlobalTheory.NefFibPrime.isClosedImmersion_spMap_zmod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:39.881401+00:00
-- url     : https://prove2.me/theorems/de8e7c7f-245c-5a16-bd43-454216f8e175
-- title:
--   Nef Fib Prime: is Closed Immersion sp Map zmod
-- statement:
--   The Nef Fib Prime construction uses the is Closed Immersion sp Map zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr.lean#L11-L12

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_b8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
open GlobalTheory GlobalTheory.NefFibPrime

theorem GlobalTheory.NefFibPrime.isClosedImmersion_spMap_zmod (p : ℕ) : IsClosedImmersion (spMap (Int.castRingHom (ZMod p))) := by sorry
