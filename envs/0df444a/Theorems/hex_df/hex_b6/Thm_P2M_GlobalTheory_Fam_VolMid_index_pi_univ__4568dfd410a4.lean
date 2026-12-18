-- Prove2me | Theorems.hex_df.hex_b6.Thm_P2M_GlobalTheory_Fam_VolMid_index_pi_univ__4568dfd410a4
-- name    : P2M_GlobalTheory_Fam_VolMid_index_pi_univ__4568dfd410a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:44:40.853367+00:00
-- url     : https://prove2.me/theorems/dfb687cd-4a6f-5a8e-ae17-46153f686d00
-- title:
--   P2 M Global Theory Fam Vol Mid index pi univ  4568dfd410a4: P2 M Global Theory Fam Vol Mid index pi univ  4568dfd410a4
-- statement:
--   The P2 M Global Theory Fam Vol Mid index pi univ  4568dfd410a4 construction uses the P2 M Global Theory Fam Vol Mid index pi univ  4568dfd410a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryChainStepIdentity.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryChainStepIdentity.lean#L21-L25

import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanLevelVolumeMulRelIndexStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsRepsRepresentUnitaryDoubleCosetsStatement
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinColTOfPinColL
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryStepValueStatement
import Definitions.hex_09.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvHaarVolumeToRealEqRelIndexIntegralStatement
import Definitions.hex_d6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryChainStepIdentity
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_90.hex_47.Thm_GlobalTheory_KFormsCmp_Hyp_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.Fam
open GlobalTheory.Fam.VolMid

theorem P2M_GlobalTheory_Fam_VolMid_index_pi_univ__4568dfd410a4 {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by sorry

alias «GlobalTheory».«Fam».«VolMid».«index_pi_univ'» := P2M_GlobalTheory_Fam_VolMid_index_pi_univ__4568dfd410a4
