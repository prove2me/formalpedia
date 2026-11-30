-- Prove2me | Theorems.hex_ef.hex_4c.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sv_le
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.sv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:51:12.104039+00:00
-- url     : https://prove2.me/theorems/ef4c2d22-effd-4180-9e4e-a347d00e53a8
-- title:
--   G5: sv le
-- statement:
--   The G5 construction uses the sv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L27-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeRpowNegLevelLe.lean#L27-L161

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.sv_le (X : Inst D L) (K : Consts) (hK : K.Nonneg) (P : ParameterChoice' D L) {a b : HH D → ℤ} (h : InWin L a b) (p : ℕ)
    (hp : p.Prime) (hpX : (p : ℝ) < L.sc.X') (t0 : HH D) :
    Sv X K a b p t0 ≤ 2 * (D.R.m : ℝ) * (Nv X p t0 : ℝ) * L.sc.a / p := by sorry
