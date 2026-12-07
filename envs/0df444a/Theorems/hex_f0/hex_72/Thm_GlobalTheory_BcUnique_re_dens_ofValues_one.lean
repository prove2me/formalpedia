-- Prove2me | Theorems.hex_f0.hex_72.Thm_GlobalTheory_BcUnique_re_dens_ofValues_one
-- name    : GlobalTheory.BcUnique.re_dens_ofValues_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:44.348556+00:00
-- url     : https://prove2.me/theorems/f072f0a1-36d6-559f-9ead-b728b20fe02e
-- title:
--   Bc Unique: re dens of Values one
-- statement:
--   The Bc Unique construction uses the re dens of Values one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBottChernMeasure.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBottChernMeasure.lean#L18-L32

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_5b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernMeasure
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
open GlobalTheory.HermFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.re_dens_ofValues_one (β : V 1 → V 1 → ℂ) :
    (dens (ofValues β : Alt 1)).re = 2 * diagVal β (EuclideanSpace.single 0 1) := by sorry
