-- Prove2me | Theorems.hex_e8.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_OActLog_cc_pderiv
-- name    : Formalism.L2.FormalSeriesBounds.OActLog.cc_pderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:55.504425+00:00
-- url     : https://prove2.me/theorems/e8c60774-6449-5d26-9282-ff3bcd467404
-- title:
--   OAct Log: cc pderiv
-- statement:
--   The OAct Log construction uses the cc pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActLog.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActLog.lean#L23-L26

import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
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
open Formalism.L2.FormalSeriesBounds.OActLog
open PartialDerivEval LogEx
variable {C : Type} [Field C] [CharZero C] {d : ℕ}

theorem Formalism.L2.FormalSeriesBounds.OActLog.cc_pderiv {σ : Type} (i : σ) (f : MvPowerSeries σ C) :
    constantCoeff (pderiv C i f) = coeff (Finsupp.single i 1) f := by sorry
