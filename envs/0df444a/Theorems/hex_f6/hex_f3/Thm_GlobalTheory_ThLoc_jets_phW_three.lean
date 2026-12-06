-- Prove2me | Theorems.hex_f6.hex_f3.Thm_GlobalTheory_ThLoc_jets_phW_three
-- name    : GlobalTheory.ThLoc.jets_phW_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:47.086485+00:00
-- url     : https://prove2.me/theorems/f6f31767-86bb-5f4f-846b-6592fcdfd9c1
-- title:
--   Th Loc: jets ph W three
-- statement:
--   The Th Loc construction uses the jets ph W three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntSExpMulTranslate.lean#L75-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntSExpMulTranslate.lean#L75-L134

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_0c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KJoint
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_b2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntSExpMulTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.Th1
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve Unif)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
open GlobalTheory GlobalTheory.ThLoc

theorem GlobalTheory.ThLoc.jets_phW_three (d : ℕ) (L : PeriodPair) (hmod : d % 4 = 3) (h3 : d % 3 = 2) (hCM : HasCMBy d L)
    (ι : ℂ ≃+* ℂ_[3]) (W : WeierstrassCurve ℂ_[3]) (hU : Unif 3 L ι W) (hW : IntCurve W)
    (i : ℕ) (hi : 1 ≤ i) : ‖C.jet (logSer W) (E.phW 3 L ι W) i‖ ≤ 1 := by sorry
