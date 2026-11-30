-- Prove2me | Theorems.hex_fc.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jt_insert_ca
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Jt_insert_ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:50:43.764628+00:00
-- url     : https://prove2.me/theorems/fcb6e71a-4f16-5cf9-a3d7-3831fb973c33
-- title:
--   B2: Jt insert ca
-- statement:
--   The B2 construction uses the Jt insert ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L53-L54

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.Jt_insert_ca (J : Finset (Fin (r + K))) (a : Fin r) : Jt (insert (Fin.castAdd K a) J) = Jt J := by sorry
