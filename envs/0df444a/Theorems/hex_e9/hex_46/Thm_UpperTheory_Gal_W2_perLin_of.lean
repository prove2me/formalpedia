-- Prove2me | Theorems.hex_e9.hex_46.Thm_UpperTheory_Gal_W2_perLin_of
-- name    : UpperTheory.Gal.W2.perLin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:22.974749+00:00
-- url     : https://prove2.me/theorems/e946b2d7-254e-50ea-8cc3-c3e2d63e4df4
-- title:
--   W2: per Lin of
-- statement:
--   The W2 construction uses the per Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPerLin.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPerLin.lean#L9-L21

import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearEquivIntertwining
import Definitions.hex_b6.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPerLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2

theorem UpperTheory.Gal.W2.perLin_of :
    UpperTheory.Gal.W2.PerLin := by sorry
