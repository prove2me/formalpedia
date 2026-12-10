-- Prove2me | Theorems.hex_e0.hex_1c.Thm_GlobalTheory_SiegelTransposeInverse_epsD_mul_self
-- name    : GlobalTheory.SiegelTransposeInverse.epsD_mul_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:17:13.080994+00:00
-- url     : https://prove2.me/theorems/e01cfd11-52d8-584e-9fa0-1c5980ceef97
-- title:
--   Siegel Transpose Inverse: eps D mul self
-- statement:
--   The Siegel Transpose Inverse construction uses the eps D mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelParabolicConjInvTranspose.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelParabolicConjInvTranspose.lean#L66-L70

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SiegelTransposeInverse
open GlobalTheory.Doubling
open GlobalTheory.DiagThetaRule

theorem GlobalTheory.SiegelTransposeInverse.epsD_mul_self {D : D7} (S : HSp D) : epsD S * epsD S = 1 := by sorry
