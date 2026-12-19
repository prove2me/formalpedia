-- Prove2me | Theorems.hex_fd.hex_49.Thm_GlobalTheory_MixHt_arCalc_of_principalisation
-- name    : GlobalTheory.MixHt.arCalc_of_principalisation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:32:12.199524+00:00
-- url     : https://prove2.me/theorems/fd49dd68-cd97-5bc0-b8f0-5ff8ebe9d448
-- title:
--   Mix Ht: ar Calc of principalisation
-- statement:
--   The Mix Ht construction uses the ar Calc of principalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArCalcOfPrincipalisation.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArCalcOfPrincipalisation.lean#L12-L14

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_39.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormChernIntegrableOfPrincipalisationStatement
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormReciprocityOfPrincipalisationStatement
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalyticStatement
import Definitions.hex_fa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArCalcOfPrincipalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt

theorem GlobalTheory.MixHt.arCalc_of_principalisation :
    GlobalTheory.Published.Principalisation → GlobalTheory.Published.ArCalc := by sorry
