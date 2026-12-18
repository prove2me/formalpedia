-- Prove2me | Theorems.hex_e4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_CmpTied_cmpHodgeTied
-- name    : GlobalTheory.CompanionTheory.Ar.CmpTied.cmpHodgeTied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:02.983812+00:00
-- url     : https://prove2.me/theorems/e470dc3d-268a-5c01-a472-7d730626f056
-- title:
--   Cmp Tied: cmp Hodge Tied
-- statement:
--   The Cmp Tied construction uses the cmp Hodge Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpHodgeTiedHolds.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpHodgeTiedHolds.lean#L16-L48

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_dd.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphismStatement
import Definitions.hex_0a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelTwistedComparisonStatement
import Definitions.hex_14.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistFrameCompatStatement
import Definitions.hex_08.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistEigenCompatStatement
import Definitions.hex_d8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistLatticeCompatStatement
import Definitions.hex_80.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompatStatement
import Definitions.hex_24.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpHodgeTiedHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpTied
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.CmpTied.cmpHodgeTied : HodgeComparisonCompatibility := by sorry
