-- Prove2me | Theorems.hex_e7.hex_06.Thm_Formalism_MainNotions_DIV_Proofs_hExpl6_lower_at
-- name    : Formalism.MainNotions.DIV.Proofs.hExpl6_lower_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:21.205306+00:00
-- url     : https://prove2.me/theorems/e70647f5-52ef-5223-bf16-ae008628a2d2
-- title:
--   Proofs: h Expl6 lower at
-- statement:
--   The Proofs construction uses the h Expl6 lower at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L945-L974
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L945-L974

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}

theorem Formalism.MainNotions.DIV.Proofs.hExpl6_lower_at (P5 : ParameterChoice' D L) (hS : SizesAt L) (CTu : ℝ)
    (hTu : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CTu * D.R.m * L.sc.L) (X : DivX D) (C : ℝ) (u : D.what₂.Word) :
    -(Formalism.BasicNotions.DV.hExpl6 D L X C u + Formalism.BasicNotions.DV.meanE D (fun e => Real.log (X.kapR e))) ≤
      (500 + 2 * |CTu| + 30 * |C|) * szPol L ^ 9 * L.sc.b := by sorry
