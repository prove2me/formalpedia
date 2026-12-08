-- Prove2me | Theorems.hex_e0.hex_96.Thm_P2M_GlobalTheory_SeeSaw_KUni_inv_mul__2e20a80f5627
-- name    : P2M_GlobalTheory_SeeSaw_KUni_inv_mul__2e20a80f5627
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:25:32.628398+00:00
-- url     : https://prove2.me/theorems/e0963186-e0e8-56c0-8a15-4896eb0f6c6c
-- title:
--   P2 M Global Theory See Saw KUni inv mul  2e20a80f5627: P2 M Global Theory See Saw KUni inv mul  2e20a80f5627
-- statement:
--   The P2 M Global Theory See Saw KUni inv mul  2e20a80f5627 construction uses the P2 M Global Theory See Saw KUni inv mul  2e20a80f5627 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiTContinuous.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiTContinuous.lean#L21-L22

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_36.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiTContinuous
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.KUni
variable {D : D7} {V : HSp D}

theorem P2M_GlobalTheory_SeeSaw_KUni_inv_mul__2e20a80f5627 {G B : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hB : Bᴴ * G * B = 1) : B⁻¹ * B = 1 := by sorry

alias «GlobalTheory».«SeeSaw».«KUni».«inv_mul'» := P2M_GlobalTheory_SeeSaw_KUni_inv_mul__2e20a80f5627
