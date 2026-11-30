-- Prove2me | Theorems.hex_e5.hex_7e.Thm_P2M_CoverDenseAlt_dualMap_comp_dualMap__0f962093e460
-- name    : P2M_CoverDenseAlt_dualMap_comp_dualMap__0f962093e460
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:41.574425+00:00
-- url     : https://prove2.me/theorems/e57edc67-6e24-5685-aa80-b2dd1606046f
-- title:
--   P2 M Cover Dense Alt dual Map comp dual Map  0f962093e460: P2 M Cover Dense Alt dual Map comp dual Map  0f962093e460
-- statement:
--   The P2 M Cover Dense Alt dual Map comp dual Map  0f962093e460 construction uses the P2 M Cover Dense Alt dual Map comp dual Map  0f962093e460 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TangentVectorExtendsOverIntegers.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TangentVectorExtendsOverIntegers.lean#L14-L16

import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9f.hex_5b.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TangentVectorExtendsOverIntegers
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt

theorem P2M_CoverDenseAlt_dualMap_comp_dualMap__0f962093e460 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (f : R →+* R')
    (g : R' →+* R'') : (dualMap g).comp (dualMap f) = dualMap (g.comp f) := by sorry

alias «CoverDenseAlt».«dualMap_comp_dualMap'» := P2M_CoverDenseAlt_dualMap_comp_dualMap__0f962093e460
