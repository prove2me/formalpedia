-- Prove2me | Theorems.hex_ff.hex_5c.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_neg_size_term_le_poly_eighth
-- name    : Formalism.MainNotions.DIV.Proofs.HHParts.neg_size_term_le_poly_eighth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:55.512694+00:00
-- url     : https://prove2.me/theorems/ff5c945e-54b0-434b-a2b9-d4b1c8f2125c
-- title:
--   HHParts: neg size term le poly eighth
-- statement:
--   The HHParts construction uses the neg size term le poly eighth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L867-L911
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L867-L911

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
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

theorem Formalism.MainNotions.DIV.Proofs.HHParts.neg_size_term_le_poly_eighth (P5 : ParameterChoice' D L) (hN : SizeN L) (hK : SizeK L) (hQD : SizeQD L) (hLa : SizeLa L)
    (hBot : SizeBot L) (hEta : SizeEta L) (hDel : SizeDel L) (C : ℝ) (u : D.what₂.Word) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) :
    -Formalism.BasicNotions.DV.kernelPlaceMeanBound D L C u j ≤ 300 * szPol L ^ 8 * L.sc.b + 5 * |C| * szPol L ^ 8 * L.sc.b := by sorry
