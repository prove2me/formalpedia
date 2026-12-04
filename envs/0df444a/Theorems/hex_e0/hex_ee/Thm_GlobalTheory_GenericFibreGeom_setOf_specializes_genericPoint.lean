-- Prove2me | Theorems.hex_e0.hex_ee.Thm_GlobalTheory_GenericFibreGeom_setOf_specializes_genericPoint
-- name    : GlobalTheory.GenericFibreGeom.setOf_specializes_genericPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:37:08.117753+00:00
-- url     : https://prove2.me/theorems/e0ee71f4-1f72-5178-b26c-5e00df10328c
-- title:
--   Generic Fibre Geom: set Of specializes generic Point
-- statement:
--   The Generic Fibre Geom construction uses the set Of specializes generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibrePreimmersionIntegral.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibrePreimmersionIntegral.lean#L28-L33

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_26.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePreimmersionIntegral
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open GlobalTheory GlobalTheory.GenericFibreGeom

theorem GlobalTheory.GenericFibreGeom.setOf_specializes_genericPoint (B : Scheme.{0}) [IsIntegral B] :
    {y : B | y ⤳ genericPoint B} = {genericPoint B} := by sorry
