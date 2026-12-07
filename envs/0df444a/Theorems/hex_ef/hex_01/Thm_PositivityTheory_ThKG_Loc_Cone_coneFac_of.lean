-- Prove2me | Theorems.hex_ef.hex_01.Thm_PositivityTheory_ThKG_Loc_Cone_coneFac_of
-- name    : PositivityTheory.ThKG.Loc.Cone.coneFac_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:35.090043+00:00
-- url     : https://prove2.me/theorems/ef017d3b-2f90-5b94-8328-338394a9d7ea
-- title:
--   Cone: cone Fac of
-- statement:
--   The Cone construction uses the cone Fac of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ConeFacOf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ConeFacOf.lean#L17-L19

import Definitions.hex_37.hex_10.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ConeFacOf
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF

theorem PositivityTheory.ThKG.Loc.Cone.coneFac_of (hA : ActsEx) (hSt : StabEx) (hO : ArchOp) (hU : ArchUniq) (hPS : PositivityTheory.Mix.PureSt) (hAr : ArchCone) :
    MeasEx ∧ PositivityTheory.ThKEnd.Comp.ConeIntegralFactorisation ∧ ConeFacA ∧ ConeFacB := by sorry
