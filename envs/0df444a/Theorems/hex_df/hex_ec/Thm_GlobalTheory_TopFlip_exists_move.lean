-- Prove2me | Theorems.hex_df.hex_ec.Thm_GlobalTheory_TopFlip_exists_move
-- name    : GlobalTheory.TopFlip.exists_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:36:32.508748+00:00
-- url     : https://prove2.me/theorems/dfec9961-7def-5339-a6e3-e46f2c03fc4e
-- title:
--   Top Flip: exists move
-- statement:
--   The Top Flip construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaAtMove.lean#L62-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaAtMove.lean#L62-L111

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_c9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaHalfMovesUnderTranslateOtherPlaces
import Definitions.hex_0c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDataDifferBySplittingFactorQuotient
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_3c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberEqProdLocalGridBasesStatement
import Definitions.hex_07.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondMemberEqProdLocalGridBasesStatement
import Definitions.hex_8f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteUnitarySelfDualLatticeGridDoublingStatement
import Definitions.hex_96.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEqSmulArrowVacuaProductStatement
import Definitions.hex_51.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEqSmulProductArrowVacuaStatement
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAtMove
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_AbPartSym_exists_move
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_b1.hex_e1.Thm_GlobalTheory_ChartBaseChange_exists_move
import Theorems.hex_2b.hex_15.Thm_GlobalTheory_DefTransfer_LatMove_exists_move
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_Dict_Setup_exists_move
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_Ex_AbPartCube_exists_move
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_28.hex_24.Thm_GlobalTheory_FrameMove_exists_move
import Theorems.hex_5a.hex_bf.Thm_GlobalTheory_InertSign_exists_move
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_OneMapRef_Frames_exists_move
import Theorems.hex_79.hex_fc.Thm_GlobalTheory_PartsOccurProof_exists_move
import Theorems.hex_03.hex_22.Thm_GlobalTheory_PrimeUnif_exists_move
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_RigidGeneric_exists_move
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_SS_FinUnion_exists_move
import Theorems.hex_25.hex_fa.Thm_GlobalTheory_TorsFrameInt_exists_move
import Theorems.hex_97.hex_92.Thm_GlobalTheory_UnRep_Move_exists_move
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnitaryCharacter_exists_move
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopFlip
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {μ₀ : T}
set_option maxHeartbeats 1000000

theorem GlobalTheory.TopFlip.exists_move (hL : L.Is μ₀) (hst : ∀ t, SquareStanding G t) {W : G.Weil} (B : Frames G) (ρ : RealMatch W) {i j : Fin D.R.m}
    {X : TriG G i j} (hX : TopGrid W i j X) {νH}
    (hI : X.Is W.ψ W.θ (fun t => GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.alpha G t i j) (fun _ => GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.beta G i j) νH (locPl G))
    {AV : Fr (spV G i j)} {AV₁ : Fr (spV₁ G i j)} (hV : IsGridFr W _ AV) (hV₁ : IsGridFr W _ AV₁) :
    ∃ h ∈ GfC (spX G i j), ∃ (cA cB : ℂ) (y : (AE D)ˣ), cA ≠ 0 ∧ cB ≠ 0 ∧ ∀ t,
      IsLinA B t i j ρ (X.e t) (locFst B t X) (cA⁻¹ • X.ω t (1, h) (X.f t)) ∧
      IsLinB B t i j ρ (X.e t) (locSnd B t X) ((cB * (L.xi t y : ℂ))⁻¹ • X.ω' t (1, h) (X.f' t)) := by sorry
