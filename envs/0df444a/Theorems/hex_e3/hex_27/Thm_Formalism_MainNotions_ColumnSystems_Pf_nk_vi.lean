-- Prove2me | Theorems.hex_e3.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_vi
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_vi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:16:03.370923+00:00
-- url     : https://prove2.me/theorems/e3276461-97c5-5a76-8583-8097759afbdc
-- title:
--   Pf: nk vi
-- statement:
--   The Pf construction uses the nk vi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NkExponent.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NkExponent.lean#L9-L28

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_vi (c Ah ρ u τ : ℝ) (hc : 0 < c) (hA : 0 < Ah) (hρ0 : 0 ≤ ρ) (hρc : ρ ≤ c) (hρA : ρ ≤ Ah) (hu0 : 0 ≤ u)
    (hτ0 : 0 < τ) (hτ : τ < 1 / 4) (hu : 2 * τ * max c Ah < u) : ρ * (c + Ah - u - ρ) ≤ (1 - τ) * (c * Ah) := by sorry
