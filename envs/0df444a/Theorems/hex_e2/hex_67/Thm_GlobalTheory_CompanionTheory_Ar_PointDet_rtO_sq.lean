-- Prove2me | Theorems.hex_e2.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PointDet_rtO_sq
-- name    : GlobalTheory.CompanionTheory.Ar.PointDet.rtO_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:51.842729+00:00
-- url     : https://prove2.me/theorems/e2679593-80a8-5834-a868-52d386f1c467
-- title:
--   Point Det: rt O sq
-- statement:
--   The Point Det construction uses the rt O sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSqrtNegDiscPoint.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSqrtNegDiscPoint.lean#L51-L56

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_31.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedGroupSmoothRelDim
import Definitions.hex_63.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EmbeddingFactorsThroughCmType
import Definitions.hex_be.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMultLabelRank
import Definitions.hex_ce.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSqrtNegDiscPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PointDet

theorem GlobalTheory.CompanionTheory.Ar.PointDet.rtO_sq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l) :
    rtO c ^ 2 = -(H.d : 𝓞 c.F) := by sorry
