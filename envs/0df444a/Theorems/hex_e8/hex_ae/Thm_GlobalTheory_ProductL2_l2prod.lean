-- Prove2me | Theorems.hex_e8.hex_ae.Thm_GlobalTheory_ProductL2_l2prod
-- name    : GlobalTheory.ProductL2.l2prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:56:31.61492+00:00
-- url     : https://prove2.me/theorems/e8aeb5d3-dd21-59bf-80b2-db8916e2932d
-- title:
--   Product L2: l2prod
-- statement:
--   The Product L2 construction uses the l2prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductL2Positive.lean#L55-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductL2Positive.lean#L55-L94

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_fc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBruhatFunctionLocalBesselIntegralEqL2MassStatement
import Definitions.hex_cb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstSmulPiLocalMeasuresStatement
import Definitions.hex_75.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubgroupHaarEqConstSmulPiLocalMeasuresStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupHaarProductEqPiLocalImageStatement
import Definitions.hex_94.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselNormSqBruhatProductStatement
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiPulledBackUnipotentMeasureEqBesselImageStatement
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductL2Positive
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ProductL2
open Formalism.L2.SG.Pf.AmpWinLoc

theorem GlobalTheory.ProductL2.l2prod : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (θ : ℝ) (C : Choice X θ) (hB : WuBessel C) (u : D.what₂.Word), 0 < θ → Formalism.L2.SG.ConcreteSettingExists.GapHyp D → 0 < (X.muN u (Y.FN u)).toReal → 0 < (X.muH u Set.univ).toReal → (∀ τ, 0 < (l2SG (C.nuS u τ) (phiOf hB u τ)).toReal) ∧ (∏ τ, (l2SG (C.nuS u τ) (phiOf hB u τ)).toReal) * (Measure.pi (fun _ : D.what₂.Tau => muNB D θ) ((fun (x : X.B.I.Ginf) (τ : D.what₂.Tau) => (Matrix.of.symm (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) (x (vOf X τ))) : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)) '' Y.FN u)).toReal = (X.muN u (Y.FN u)).toReal * (X.muH u Set.univ).toReal := by sorry
