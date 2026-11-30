-- Prove2me | Theorems.hex_e5.hex_be.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_killE
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.killE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:58:30.336214+00:00
-- url     : https://prove2.me/theorems/e5be83ad-4afd-508c-90b0-7b65a8a05920
-- title:
--   Partial Deriv Eval: kill E
-- statement:
--   The Partial Deriv Eval construction uses the kill E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L208-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L208-L222

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.killE (A : Pt C 3 dd) (A' : Pt C 2 dd) (hA0 : ∀ j, constantCoeff (A j) = 0)
    (hA : ∀ j, ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (A j) = A' j) (f : PS C 2 dd) :
    ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (ev (n := 3) ![A, pt C dd 2] f) =
      ev (n := 2) ![A', 0] f := by sorry
