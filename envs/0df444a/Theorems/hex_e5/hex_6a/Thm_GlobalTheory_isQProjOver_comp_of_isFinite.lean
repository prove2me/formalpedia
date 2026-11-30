-- Prove2me | Theorems.hex_e5.hex_6a.Thm_GlobalTheory_isQProjOver_comp_of_isFinite
-- name    : GlobalTheory.isQProjOver_comp_of_isFinite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:29.863081+00:00
-- url     : https://prove2.me/theorems/e56adb1e-5abb-5b41-9a6f-79767598714e
-- title:
--   Global Theory: is QProj Over comp of is Finite
-- statement:
--   The Global Theory construction uses the is QProj Over comp of is Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl.lean#L33-L34

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
variable {R : Type} [CommRing R] {X Y : Scheme.{0}}

theorem GlobalTheory.isQProjOver_comp_of_isFinite (f : Y ⟶ X) [IsFinite f] {s : X ⟶ Sp R}
    (h : IsQProjOver s) : IsQProjOver (f ≫ s) := by sorry
