-- Prove2me | Theorems.hex_fd.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_LogEx_invar
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.invar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:58.046114+00:00
-- url     : https://prove2.me/theorems/fd9d0206-e7b5-5595-a97e-1889fec5de2b
-- title:
--   Log Ex: invar
-- statement:
--   The Log Ex construction uses the invar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L108-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L108-L143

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

theorem Formalism.L2.FormalSeriesBounds.LogEx.invar (i k : Fin d) :
    ev (n := 2) ![G.F] (Mm G i k) =
      ∑ l, pderiv C ((1 : Fin 2), l) (G.F i) * ev (n := 2) ![pt C d 1] (Mm G l k) := by sorry
