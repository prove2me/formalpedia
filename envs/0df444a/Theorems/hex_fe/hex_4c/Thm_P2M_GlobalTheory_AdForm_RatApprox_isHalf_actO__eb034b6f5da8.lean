-- Prove2me | Theorems.hex_fe.hex_4c.Thm_P2M_GlobalTheory_AdForm_RatApprox_isHalf_actO__eb034b6f5da8
-- name    : P2M_GlobalTheory_AdForm_RatApprox_isHalf_actO__eb034b6f5da8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:08.502578+00:00
-- url     : https://prove2.me/theorems/fe4c1186-5927-549d-a4cc-f76d06e5a9fe
-- title:
--   P2 M Global Theory Ad Form Rat Approx is Half act O  eb034b6f5da8: P2 M Global Theory Ad Form Rat Approx is Half act O  eb034b6f5da8
-- statement:
--   The P2 M Global Theory Ad Form Rat Approx is Half act O  eb034b6f5da8 construction uses the P2 M Global Theory Ad Form Rat Approx is Half act O  eb034b6f5da8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTwistRationalLevelElementsSameCharacters.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTwistRationalLevelElementsSameCharacters.lean#L31-L37

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_cf.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIffOfCarries
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_03.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTrivialCharLevelEltRationalAtTwistPrimesStatement
import Definitions.hex_bf.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelExistsAdelicLevelTrivialRealLiftStatement
import Definitions.hex_58.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharacterEqAtDetRootsOfCongruentStatement
import Definitions.hex_84.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfMatrixMoveDeepCongruenceBoundStatement
import Definitions.hex_a5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistRationalLevelElementsSameCharacters
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RatApprox

theorem P2M_GlobalTheory_AdForm_RatApprox_isHalf_actO__eb034b6f5da8 {D : D7} {S T : HSp D} {e : AE D} (g : GA D S) (h : GA D T) {u : WO S T} (hu : IsHalf e u) :
    IsHalf e (actO S T g h u) := by sorry

alias «GlobalTheory».«AdForm».«RatApprox».«isHalf_actO'» := P2M_GlobalTheory_AdForm_RatApprox_isHalf_actO__eb034b6f5da8
