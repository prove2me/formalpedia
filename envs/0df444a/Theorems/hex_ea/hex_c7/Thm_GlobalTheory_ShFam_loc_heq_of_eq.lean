-- Prove2me | Theorems.hex_ea.hex_c7.Thm_GlobalTheory_ShFam_loc_heq_of_eq
-- name    : GlobalTheory.ShFam.loc_heq_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:12:21.376496+00:00
-- url     : https://prove2.me/theorems/eac7bc91-de7e-5d2e-86d3-74c2486dfe5c
-- title:
--   Sh Fam: loc heq of eq
-- statement:
--   The Sh Fam construction uses the loc heq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PeriodComparisonProvisional.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PeriodComparisonProvisional.lean#L34-L36

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PeriodComparisonProvisional
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}

theorem GlobalTheory.ShFam.loc_heq_of_eq {P P' : ModuliIntegralCharts.Prov D} (hP : P = P') {d : P.Dat} {d' : P'.Dat} (hd : HEq d d') (p : ℕ) :
    HEq (P.loc d p) (P'.loc d' p) := by sorry
