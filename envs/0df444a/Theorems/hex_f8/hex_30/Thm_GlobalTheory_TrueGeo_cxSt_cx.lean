-- Prove2me | Theorems.hex_f8.hex_30.Thm_GlobalTheory_TrueGeo_cxSt_cx
-- name    : GlobalTheory.TrueGeo.cxSt_cx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:42:37.319488+00:00
-- url     : https://prove2.me/theorems/f830f9a8-ccaa-539a-b2bc-826978fa1c7d
-- title:
--   True Geo: cx St cx
-- statement:
--   The True Geo construction uses the cx St cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MSmoothOfWeightIffIsCInf.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MSmoothOfWeightIffIsCInf.lean#L24-L24

import Mathlib
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CxStage
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.cxSt_cx : (cxSt F).cx = Var.cx := by sorry
