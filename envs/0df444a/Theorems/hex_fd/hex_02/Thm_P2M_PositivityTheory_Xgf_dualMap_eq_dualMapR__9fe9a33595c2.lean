-- Prove2me | Theorems.hex_fd.hex_02.Thm_P2M_PositivityTheory_Xgf_dualMap_eq_dualMapR__9fe9a33595c2
-- name    : P2M_PositivityTheory_Xgf_dualMap_eq_dualMapR__9fe9a33595c2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:00.522975+00:00
-- url     : https://prove2.me/theorems/fd02fbeb-3322-5cb2-bd2e-cec785f2bcc0
-- title:
--   P2 M Positivity Theory Xgf dual Map eq dual Map R  9fe9a33595c2: P2 M Positivity Theory Xgf dual Map eq dual Map R  9fe9a33595c2
-- statement:
--   The P2 M Positivity Theory Xgf dual Map eq dual Map R  9fe9a33595c2 construction uses the P2 M Positivity Theory Xgf dual Map eq dual Map R  9fe9a33595c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DualMapCompAlgebraMap.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DualMapCompAlgebraMap.lean#L36-L36

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLieNormSqBaseChange
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_01.hex_9f.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DualMapCompAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgf
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem P2M_PositivityTheory_Xgf_dualMap_eq_dualMapR__9fe9a33595c2 (f : R →+* R') : dualMap f = ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f := by sorry

alias «PositivityTheory».«Xgf».«dualMap_eq_dualMapR'» := P2M_PositivityTheory_Xgf_dualMap_eq_dualMapR__9fe9a33595c2
