-- Prove2me | Theorems.hex_ef.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_propFTop
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.propFTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:48.701005+00:00
-- url     : https://prove2.me/theorems/efbd8baf-3fcb-5d84-adb6-c04692c45828
-- title:
--   Flat: prop FTop
-- statement:
--   The Flat construction uses the prop FTop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PropFTopHolds.lean#L25-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PropFTopHolds.lean#L25-L97

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_a4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaTermLogDegreeBoundStatement
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_83.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootFlatPushforwardGeoFunStatement
import Definitions.hex_ee.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBoundStatement
import Definitions.hex_c5.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.propFTop : PropFTop := by sorry
