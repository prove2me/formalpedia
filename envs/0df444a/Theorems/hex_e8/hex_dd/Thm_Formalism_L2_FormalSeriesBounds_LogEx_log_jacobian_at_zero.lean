-- Prove2me | Theorems.hex_e8.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_LogEx_log_jacobian_at_zero
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.log_jacobian_at_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:45:42.880056+00:00
-- url     : https://prove2.me/theorems/e8dd1c66-8400-4513-ae78-32721afd3272
-- title:
--   Log Ex: log jacobian at zero
-- statement:
--   The Log Ex construction uses the log jacobian at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L302-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L302-L303

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)

theorem Formalism.L2.FormalSeriesBounds.LogEx.log_jacobian_at_zero (a k : Fin d) :
    ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), k) (G.F a)) = Mm G a k := by sorry
