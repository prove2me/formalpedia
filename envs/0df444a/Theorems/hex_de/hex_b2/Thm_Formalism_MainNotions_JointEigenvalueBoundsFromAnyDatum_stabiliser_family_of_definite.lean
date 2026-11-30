-- Prove2me | Theorems.hex_de.hex_b2.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_stabiliser_family_of_definite
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.stabiliser_family_of_definite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:52.225795+00:00
-- url     : https://prove2.me/theorems/deb27073-ecf6-5f19-935f-cea51c092d40
-- title:
--   Joint Eigenvalue Bounds From Any Datum: stabiliser family of definite
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the stabiliser family of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L38-L39

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.stabiliser_family_of_definite (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF3 Fm := by sorry
