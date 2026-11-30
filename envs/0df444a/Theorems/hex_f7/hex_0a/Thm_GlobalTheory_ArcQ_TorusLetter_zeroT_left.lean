-- Prove2me | Theorems.hex_f7.hex_0a.Thm_GlobalTheory_ArcQ_TorusLetter_zeroT_left
-- name    : GlobalTheory.ArcQ.TorusLetter.zeroT_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:24:05.144475+00:00
-- url     : https://prove2.me/theorems/f70a94b4-359c-555f-b5c2-117ff3d9f88f
-- title:
--   Torus Letter: zero T left
-- statement:
--   The Torus Letter construction uses the zero T left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnVecTorusLetter.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnVecTorusLetter.lean#L58-L61

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TorusLetter
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem GlobalTheory.ArcQ.TorusLetter.zeroT_left {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) (T : Over (Sp R)) :
    (Out.DegPre.zeroT D T).left = T.hom ≫ (η[D.P.A]).left := by sorry
