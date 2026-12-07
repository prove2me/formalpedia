-- Prove2me | Theorems.hex_f9.hex_28.Thm_GlobalTheory_CovNFormulaPf_main
-- name    : GlobalTheory.CovNFormulaPf.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:03.183146+00:00
-- url     : https://prove2.me/theorems/f92881e7-331f-5b80-8705-a5f7da435116
-- title:
--   Cov NFormula Pf: main
-- statement:
--   The Cov NFormula Pf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeUnipotentIntegralNormalisedHaar.lean#L21-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeUnipotentIntegralNormalisedHaar.lean#L21-L47

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFundDomainVolumeClassicalStatement
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadical
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaar
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_f9.hex_b8.Thm_GlobalTheory_CovDom_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovNFormulaPf

theorem GlobalTheory.CovNFormulaPf.main : Formalism.L2.SG.Pf.LoopBCovN.CovNFormula := by sorry
