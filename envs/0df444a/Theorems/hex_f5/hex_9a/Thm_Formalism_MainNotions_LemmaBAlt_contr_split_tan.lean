-- Prove2me | Theorems.hex_f5.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_contr_split_tan
-- name    : Formalism.MainNotions.LemmaBAlt.contr_split_tan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:15.295657+00:00
-- url     : https://prove2.me/theorems/f59a6b04-2a01-5e29-914c-acf85ee1eb1b
-- title:
--   Lemma BAlt: contr split tan
-- statement:
--   The Lemma BAlt construction uses the contr split tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L25-L32

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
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
open B2
variable {r K : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.contr_split_tan (x : Fin (r + K) → P) (hx : ∀ a : Fin r, x (Fin.castAdd K a) = 0)
    (pl : Finset (Fin r) → P) (tn : Finset (Fin K) → P) (J : Finset (Fin (r + K))) :
    contrR x (fun J => pl (Jp J) * tn (Jt J)) J = pl (Jp J) * contrR (fun b => x (Fin.natAdd r b)) tn (Jt J) := by sorry
