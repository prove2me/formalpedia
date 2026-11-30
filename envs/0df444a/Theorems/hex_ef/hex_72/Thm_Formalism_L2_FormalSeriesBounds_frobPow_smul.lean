-- Prove2me | Theorems.hex_ef.hex_72.Thm_Formalism_L2_FormalSeriesBounds_frobPow_smul
-- name    : Formalism.L2.FormalSeriesBounds.frobPow_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:04.255464+00:00
-- url     : https://prove2.me/theorems/ef724c3d-7b0e-58f2-bc53-75d6a33dbbd4
-- title:
--   Formal Series Bounds: frob Pow smul
-- statement:
--   The Formal Series Bounds construction uses the frob Pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FrobPowSmul.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FrobPowSmul.lean#L7-L17

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_69.hex_6b.Def_Formalism_LocalToGlobal_CharacterGerms_FrobPowSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.frobPow_smul : ∀ (C : Type) [Field C] (V : VF C) (σ : Type) (f : MvPowerSeries σ C), IntS V f →
    ∀ μ : σ →₀ ℕ, V.MM (MvPowerSeries.coeff (V.l • μ) (f ^ V.l) - MvPowerSeries.coeff μ f ^ V.l) := by sorry
