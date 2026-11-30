-- Prove2me | Theorems.hex_e6.hex_09.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_AdmF_of
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.AdmF_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:11:42.892369+00:00
-- url     : https://prove2.me/theorems/e6099de3-9ca4-52a7-9924-939055df5382
-- title:
--   Joint Eigenvalue Bounds From Any Datum: Adm F of
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the Adm F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L50-L56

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.AdmF_of {Y : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, S.TermTie (Fm.D x i)}
    (X : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), S.LocalSplitGroups.TermLocs (Fm.D x i) (Y x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ)
    (h : ThinScalesBound.OrbitValuationBound Fm) (h6 : JointEigenvalueBoundsFromAnyDatum.admF6 Fm) (h7 : JointEigenvalueBoundsFromAnyDatum.admF7 Fm) (h8 : JointEigenvalueBoundsFromAnyDatum.admF8 Fm X cN)
    (h9 : JointEigenvalueBoundsFromAnyDatum.admF9 Fm X) : JointEigenvalueBoundsFromAnyDatum.AdmF Fm X cN := by sorry
