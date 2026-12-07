-- Prove2me | Theorems.hex_f5.hex_fb.Thm_GlobalTheory_ThKFockDer_jm_mul_self
-- name    : GlobalTheory.ThKFockDer.jm_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:12:49.618034+00:00
-- url     : https://prove2.me/theorems/f5fb7f05-68e4-5c3f-bd5e-d4fe069eb29b
-- title:
--   Th KFock Der: jm mul self
-- statement:
--   The Th KFock Der construction uses the jm mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanLaplacianPolData.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanLaplacianPolData.lean#L39-L40

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_00.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitianStatement
import Definitions.hex_8a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLaplacianPolData
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_RealLift_OneParam_jm_mul_self
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_UnitaryPolar_jm_mul_self
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_VacBridge_jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThKFockDer
open Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.RealLift GlobalTheory.RealLift.Main
open scoped Classical

theorem GlobalTheory.ThKFockDer.jm_mul_self (P Q : ℕ) : Jm P Q * Jm P Q = 1 := by sorry
