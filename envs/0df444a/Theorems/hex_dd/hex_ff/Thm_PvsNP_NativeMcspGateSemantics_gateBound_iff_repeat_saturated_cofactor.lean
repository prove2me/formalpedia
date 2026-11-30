-- Prove2me | Theorems.hex_dd.hex_ff.Thm_PvsNP_NativeMcspGateSemantics_gateBound_iff_repeat_saturated_cofactor
-- name    : PvsNP.NativeMcspGateSemantics.gateBound_iff_repeat_saturated_cofactor
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T07:29:46.227828+00:00
-- url     : https://prove2.me/theorems/ddff0810-7820-4a0f-875b-c9d1aed7bf15
-- title:
--   A saturated native circuit cofactor has a unique size-bounded extension
-- statement:
--   Fix any block of input coordinates to prescribed Boolean values. If the resulting truth-table cofactor has minimum native gate count exactly s, with s at least two, then the full truth table has a native circuit with at most s gates exactly when it repeats the cofactor on all assignments to the fixed coordinates.
-- source:
--   Native gate elimination for exact MCSP, saturated cofactor criterion in PvsNPMcspCofactorSaturation.lean.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.NativeMcspGateSemantics.gateBound_iff_repeat_saturated_cofactor {n k m s : ℕ} (positive : 2 ≤ s)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) (f : Table n)
    (fit : gateBound (cofactor split pin f) s)
    (saturated : ¬ gateBound (cofactor split pin f) (s-1)) :
    gateBound f s ↔ f = extendCofactor split (cofactor split pin f) := by sorry
