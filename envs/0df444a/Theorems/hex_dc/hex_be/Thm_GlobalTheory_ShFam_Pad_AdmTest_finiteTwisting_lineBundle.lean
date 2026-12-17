-- Prove2me | Theorems.hex_dc.hex_be.Thm_GlobalTheory_ShFam_Pad_AdmTest_finiteTwisting_lineBundle
-- name    : GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_lineBundle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:57.769939+00:00
-- url     : https://prove2.me/theorems/dcbe9731-39a7-5006-a43c-7944699fe3f4
-- title:
--   Adm Test: finite Twisting line Bundle
-- statement:
--   The Adm Test construction uses the finite Twisting line Bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L16-L16

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest

theorem GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_lineBundle (R : Type) [CommRing R] (N : ℕ) : (finiteCoverTwistingSheaf R N).lb = GlobalTheory.ProjSpace.O1 R N := by sorry
