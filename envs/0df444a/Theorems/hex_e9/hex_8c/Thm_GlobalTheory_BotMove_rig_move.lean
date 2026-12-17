-- Prove2me | Theorems.hex_e9.hex_8c.Thm_GlobalTheory_BotMove_rig_move
-- name    : GlobalTheory.BotMove.rig_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:44.266207+00:00
-- url     : https://prove2.me/theorems/e98ca29c-35e6-557d-8a4c-db49bb25bb81
-- title:
--   Bot Move: rig move
-- statement:
--   The Bot Move construction uses the rig move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeesawTripleMovedToSelfDualIsValid.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeesawTripleMovedToSelfDualIsValid.lean#L33-L36

import Mathlib
import Definitions.hex_03.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLattice
import Definitions.hex_a3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumNegHomEqVacuumMovedLattices
import Definitions.hex_c9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumHomEqVacuumMovedLattices
import Definitions.hex_65.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedFiniteDatumNegHomEqStandardPairFirst
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedFiniteDatumEqStandardPairSecondMemberStatement
import Definitions.hex_1c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainRightTranslateUnitaryStatement
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_df.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveTriLat
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeesawTripleMovedToSelfDualIsValid
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.Grid Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Mult MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.BotMove

theorem GlobalTheory.BotMove.rig_move {D : D7} {V : HSp D} (rr : Rig V) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (g : GA D V)
    (hr : rr.Is) (hΛ : IsSelfDualC V Λ) (hm : GlobalTheory.FinPl.Moves V g rr.Λ Λ (fun _ => True)) :
    Rig.Is (⟨Λ, Lev.finE V g * rr.β, rr.s, rr.B⟩ : Rig V) := by sorry
