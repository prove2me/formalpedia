-- Prove2me | Theorems.hex_f0.hex_70.Thm_Kyprianou_Ch05_dynkinLampertiReferenceRectangleV1
-- name    : Kyprianou.Ch05.dynkinLampertiReferenceRectangleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:38:36.227377+00:00
-- url     : https://prove2.me/theorems/f0706114-4214-46fe-a456-0f1e0a78a9a1
-- title:
--   The reference density rectangle equals the stable potential-tail kernel
-- statement:
--   The reference density rectangle equals the stable potential-tail kernel
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiReferenceRectangleV1 (alpha a b c : Real) (ha : 0 < alpha) (hα : alpha < 1)
    (hA : 0 < a) (hB : 0 < b) (hbc : b < c) (hc : c < 1) :
    ((((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))) (Ioi a ×ˢ Ico b c)).toReal =
      ∫ z in Ioc (1-c) (1-b), (1+a-z)^(-alpha)/Real.Gamma (1-alpha) ∂((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha))) := by sorry
