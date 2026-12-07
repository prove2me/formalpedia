-- Prove2me | Theorems.hex_fd.hex_fe.Thm_GlobalTheory_PencilDiscDeg_CoeffDeg_mono
-- name    : GlobalTheory.PencilDiscDeg.CoeffDeg.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:56:10.824274+00:00
-- url     : https://prove2.me/theorems/fdfe3a82-5f04-5f11-acaa-7a157035e456
-- title:
--   Coeff Deg: mono
-- statement:
--   The Coeff Deg construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L20-L21

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLe
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDiscDeg
variable {F : Type} [Field F] {σ : Type}

theorem GlobalTheory.PencilDiscDeg.CoeffDeg.mono {e e' : ℕ} {P : Polynomial (MvPolynomial σ F)} (h : CoeffDeg e P) (he : e ≤ e') :
    CoeffDeg e' P := by sorry
