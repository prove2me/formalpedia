-- Prove2me | Theorems.hex_e4.hex_8f.Thm_ThreeSum_WeightedGlobalNativePairAccess_exists_pair
-- name    : ThreeSum.WeightedGlobalNativePairAccess.exists_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T15:22:58.00511+00:00
-- url     : https://prove2.me/theorems/e48f1e39-41ae-41e0-b283-9d8629707b9d
-- title:
--   Weighted Global Native Pair Access: exists pair
-- statement:
--   Equal dictionary keys and exact address/group lookups produce a literal
--   physical pair. Both source records retain their original position IDs.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryNativePairAccess.lean#L42-L66
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryNativePairAccess.lean#L42-L66

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_15.hex_ec.Def_Submission_Weighted_Global_TernaryCanonicalNativeCompleteness
import Definitions.hex_73.hex_43.Def_Submission_Weighted_Global_TernaryCompactPairedSupport
import Definitions.hex_10.hex_d2.Def_Submission_Weighted_Global_TernaryNativePairAccess
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalNativePairAccess
open Finset TernaryJointType WeightedGlobalNativePairMoments TernarySourceHostModel
set_option maxHeartbeats 2000000

theorem ThreeSum.WeightedGlobalNativePairAccess.exists_pair {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (i b c j k : ℕ) (W V : TritWord N)
    (hb : b<S.left.NL) (hc : c<S.right.NL)
    (hj : j<LightTernarySourceHost.size S.left.xs S.left.J)
    (hk : k<LightTernarySourceHost.size S.right.xs S.right.J)
    (hL : S.left.input b=LightTernarySourceHost.dictionary S.left.xs S.left.p0 S.left.J j)
    (hR : S.right.input c=LightTernarySourceHost.dictionary S.right.xs S.right.p0 S.right.J k)
    (hGL : S.left.group j=S.front.group i) (hGR : S.right.group k=S.front.group i)
    (hWL : TernaryCodeSemantics.address (S.front.E.word (S.left.key j))=
      TernaryCodeSemantics.address W)
    (hWR : TernaryCodeSemantics.address (S.front.E.word (S.right.key k))=
      TernaryCodeSemantics.address V)
    (hadd : TernaryConvolution.Adds W V (S.front.Q i)) :
    ∃ p : Pair S i, p.val.1.1=b ∧ p.val.2.1=c := by sorry
