-- Prove2me | Theorems.hex_fb.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:15.139039+00:00
-- url     : https://prove2.me/theorems/fb0fafef-8e63-5bf2-b83f-70ffd98fc9da
-- title:
--   Wedge Frame: wedge ne zero
-- statement:
--   The Wedge Frame construction uses the wedge ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L27-L34

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

theorem GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_ne_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    {n : ℕ} (v : Fin n → V) (hv : LinearIndependent Ω v) : exteriorPower.ιMulti Ω n v ≠ 0 := by sorry
