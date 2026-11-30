-- Prove2me | Theorems.hex_ef.hex_36.Thm_ColomboGeneralK2_localPf_pullback_fin
-- name    : ColomboGeneralK2.localPf_pullback_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:08.306743+00:00
-- url     : https://prove2.me/theorems/ef362a11-8ce5-5bdf-b765-60a4f0299082
-- title:
--   Colombo General K2: local Pf pullback fin
-- statement:
--   The same `4 x 2s` identity stated for the local recursive Pfaffian.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L234-L238
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L234-L238

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.localPf_pullback_fin {s : Nat} (Z : Fin s → Fin 4 → Fin 2 → R)
    (w : Fin s → R) :
    localPf (pullbackList Z w (List.ofFn fun t ↦ t)) [0, 1, 2, 3] =
      pairDetSum Z w (List.ofFn fun t ↦ t) := by sorry
