-- Prove2me | Theorems.hex_f9.hex_68.Thm_GlobalTheory_InertZeta_LeviSum_int_geom
-- name    : GlobalTheory.InertZeta.LeviSum.int_geom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T17:21:49.875242+00:00
-- url     : https://prove2.me/theorems/f9686fc8-e373-453f-a697-dfa4ebeab608
-- title:
--   Levi Sum: int geom
-- statement:
--   The Levi Sum construction uses the int geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryLeviSummationGeometricSeries.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryLeviSummationGeometricSeries.lean#L8-L21

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryLeviSummationGeometricSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.InertZeta GlobalTheory.InertZeta.LeviSum

theorem GlobalTheory.InertZeta.LeviSum.int_geom (β y₀ : ℂ) (hβ : β ≠ 0) (h1 : ‖y₀ * β‖ < 1) (h2 : ‖y₀ / β‖ < 1) :
    HasSum (fun a : ℤ => β ^ a * y₀ ^ a.natAbs) ((1 - y₀ * β)⁻¹ + y₀ / β * (1 - y₀ / β)⁻¹) := by sorry
