-- Prove2me | Theorems.hex_f3.hex_28.Thm_GlobalTheory_TorusTangent_dlog_iff_hasVal
-- name    : GlobalTheory.TorusTangent.dlog_iff_hasVal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:38.499177+00:00
-- url     : https://prove2.me/theorems/f3289e17-c92b-5187-896a-291d235b75c0
-- title:
--   Torus Tangent: dlog iff has Val
-- statement:
--   The Torus Tangent construction uses the dlog iff has Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L214-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L214-L218

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]

theorem GlobalTheory.TorusTangent.dlog_iff_hasVal (ν : Out.GtPt D (epsR A)) (hb : ν.b = Out.DegPre.zeroT D (epsR A)) (x : D.X)
    {c : Γ(Sp (DualNumber A), ⊤)ˣ} (hc : HasVal (ν.s x) c) (a : A) :
    Dlog ν x a ↔ (valR (𝟙 _) ⊤ c.val).snd = (valR (𝟙 _) ⊤ c.val).fst * a := by sorry
