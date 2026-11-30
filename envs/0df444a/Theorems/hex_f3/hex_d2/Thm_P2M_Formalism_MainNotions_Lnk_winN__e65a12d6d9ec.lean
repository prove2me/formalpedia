-- Prove2me | Theorems.hex_f3.hex_d2.Thm_P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec
-- name    : P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:03:52.068815+00:00
-- url     : https://prove2.me/theorems/f3d230be-d195-55d6-897f-f0477fdb754f
-- title:
--   P2 M Formalism Main Notions Lnk win N  e65a12d6d9ec: P2 M Formalism Main Notions Lnk win N  e65a12d6d9ec
-- statement:
--   The P2 M Formalism Main Notions Lnk win N  e65a12d6d9ec construction uses the P2 M Formalism Main Notions Lnk win N  e65a12d6d9ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1731-L1805
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1731-L1805

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec (hT : D.host.secondSet_card_lower_bound) (sN : SizeN L) (sLw : SizeLw L) (CT ka : ℝ) (hCT : D.host.CT2 ≤ CT)
    (hCT0 : 0 < CT) (hk1 : ka ≤ L.sc.eps / 2) (hk2 : 12 * ka * CT ^ 2 ≤ L.sc.eps ^ 2)
    (h3 : 3 ≤ L.sc.x) (hE : 2 * Real.log (Real.log L.sc.x) ≤ ka * Real.log L.sc.x) :
    L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n := by sorry

alias «Formalism».«MainNotions».«Lnk».«winN'» := P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec
