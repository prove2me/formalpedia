-- Prove2me | Theorems.hex_eb.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_FunEq_frobX_of
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.frobX_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:45:12.981053+00:00
-- url     : https://prove2.me/theorems/ebd76e51-b111-55fa-8954-09e9e0bfa762
-- title:
--   Fun Eq: frob X of
-- statement:
--   The Fun Eq construction uses the frob X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndexRaiseFirst.lean#L74-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndexRaiseFirst.lean#L74-L97

import Definitions.hex_9e.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroRestrictPoints
import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.FunEq.frobX_of {f : PS C 3 dd} (hi : IntS V f) (hd : FrobD V f) : FrobX V f := by sorry
