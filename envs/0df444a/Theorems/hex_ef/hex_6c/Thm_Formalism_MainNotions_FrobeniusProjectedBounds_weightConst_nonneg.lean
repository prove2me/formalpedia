-- Prove2me | Theorems.hex_ef.hex_6c.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_weightConst_nonneg
-- name    : Formalism.MainNotions.FrobeniusProjectedBounds.weightConst_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:21.161459+00:00
-- url     : https://prove2.me/theorems/ef6cb500-6222-5238-86fd-b7088ad8feb6
-- title:
--   Frobenius Projected Bounds: weight Const nonneg
-- statement:
--   The Frobenius Projected Bounds construction uses the weight Const nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusProjectedBounds.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusProjectedBounds.lean#L222-L226

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrobeniusProjectedBounds
open Formalism.BasicNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.FrobeniusProjectedBounds.weightConst_nonneg (D : D7) (u : D.what₂.Word) : 0 ≤ c0 D.s u := by sorry
