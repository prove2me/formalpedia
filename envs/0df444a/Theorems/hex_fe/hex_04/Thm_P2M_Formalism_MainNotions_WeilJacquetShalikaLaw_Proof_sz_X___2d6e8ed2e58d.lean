-- Prove2me | Theorems.hex_fe.hex_04.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d
-- name    : P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:52.736119+00:00
-- url     : https://prove2.me/theorems/fe048319-d954-5825-aefc-4d45a4620c64
-- title:
--   P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   2d6e8ed2e58d: P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   2d6e8ed2e58d
-- statement:
--   The P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   2d6e8ed2e58d construction uses the P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   2d6e8ed2e58d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L180-L191

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof

theorem P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d (s : Scale) (n : ℕ) (hn : 0 < n) : s.X'' n = s.x * n * s.X' := by sorry

alias «Formalism».«MainNotions».«WeilJacquetShalikaLaw».«Proof».«sz_X''» := P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d
