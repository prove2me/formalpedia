-- Prove2me | Theorems.hex_e9.hex_4c.Thm_GlobalTheory_ThKCentreTransp_zOp_mul_right
-- name    : GlobalTheory.ThKCentreTransp.zOp_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:29.369853+00:00
-- url     : https://prove2.me/theorems/e94cfa09-8605-5fa9-8b75-1446eaa9b914
-- title:
--   Th KCentre Transp: z Op mul right
-- statement:
--   The Th KCentre Transp construction uses the z Op mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SmoothInfTransp.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SmoothInfTransp.lean#L55-L78

import Mathlib
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslationStatement
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SmoothInfTransp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKCentreTransp
open NumberField Matrix Formalism.MainNotions.S Formalism.REAL GlobalTheory.Dec
open scoped ContDiff
variable {I : AutInst}

theorem GlobalTheory.ThKCentreTransp.zOp_mul_right {f : I.GA → ℂ} (hf : ∀ xf, SmoothInf I fun y => f (y, xf)) (v : InfinitePlace I.F) (m : ℕ)
    (x b : I.GA) : zOp I v m (fun y => f (y * b)) x = zOp I v m f (x * b) := by sorry
