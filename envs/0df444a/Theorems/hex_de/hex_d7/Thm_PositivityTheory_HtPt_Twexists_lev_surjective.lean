-- Prove2me | Theorems.hex_de.hex_d7.Thm_PositivityTheory_HtPt_Twexists_lev_surjective
-- name    : PositivityTheory.HtPt.Twexists.lev_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:16.095397+00:00
-- url     : https://prove2.me/theorems/ded7050d-5c85-5748-a368-074c1062992b
-- title:
--   Twexists: lev surjective
-- statement:
--   The Twexists construction uses the lev surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twexists.lean#L319-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twexists.lean#L319-L321

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_39.hex_5d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twexists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twexists
open GlobalTheory.CompanionTheory.Ar.HT

theorem PositivityTheory.HtPt.Twexists.lev_surjective {La : Type} [AddCommGroup La] (p n : ℕ) (t : LevGrp La p n) : ∃ a, lev p n a = t := by sorry
