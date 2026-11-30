-- Prove2me | Theorems.hex_e1.hex_c4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamA_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restLamA_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:48:58.953266+00:00
-- url     : https://prove2.me/theorems/e1c48aa2-cec0-4adf-bd3f-8743defbb832
-- title:
--   Pf: rest Lam A of
-- statement:
--   The Pf construction uses the rest Lam A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamSatRestrict.lean#L36-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamSatRestrict.lean#L36-L74

import Definitions.hex_e4.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOfRests
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
import Definitions.hex_22.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamSatRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.restLamA_of (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : RestLamA := by sorry
