-- Prove2me | Theorems.hex_e6.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_b_toEuc_sub
-- name    : Formalism.MainNotions.flipTwoThree.b_toEuc_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:34.643254+00:00
-- url     : https://prove2.me/theorems/e6e611bb-e2fa-5003-a5f5-93a310af5d21
-- title:
--   flip Two Three: b to Euc sub
-- statement:
--   The flip Two Three construction uses the b to Euc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1055-L1059
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1055-L1059

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_toEuc_sub (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (w w' : Gx D i → ℂ) :
    toEuc D i s w - toEuc D i s w' = toEuc D i s (w - w') := by sorry
