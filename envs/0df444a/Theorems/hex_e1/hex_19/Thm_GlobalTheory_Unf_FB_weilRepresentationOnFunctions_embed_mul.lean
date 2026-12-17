-- Prove2me | Theorems.hex_e1.hex_19.Thm_GlobalTheory_Unf_FB_weilRepresentationOnFunctions_embed_mul
-- name    : GlobalTheory.Unf.FB.weilRepresentationOnFunctions_embed_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:19:26.114268+00:00
-- url     : https://prove2.me/theorems/e1197076-91de-5ff6-94a4-3a7e758ff382
-- title:
--   FB: weil Representation On Functions embed mul
-- statement:
--   The FB construction uses the weil Representation On Functions embed mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiIntegralOverNUnfold.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiIntegralOverNUnfold.lean#L22-L24

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldOverFlagUnipotentThetaLiftStatement
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedTermBasePointEqFlatMapPairingStatement
import Definitions.hex_27.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaIntegrandIsUnfoldingThetaStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpecStatement
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExistStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiIntegralOverNUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB

theorem GlobalTheory.Unf.FB.weilRepresentationOnFunctions_embed_mul {D : D7} {V W : HSp D} (om : Om V W) (e g : GA D V) (h : GA D W) (Φ : WO V W → ℂ) :
    om (g, h) (om (e, 1) Φ) = om (g * e, h) Φ := by sorry
