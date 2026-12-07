-- Prove2me | Theorems.hex_f3.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_reverse_population_freezes_after_finite_progeny_without_physical_contact
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_after_finite_progeny_without_physical_contact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:25:38.750745+00:00
-- url     : https://prove2.me/theorems/f3e0b7b4-d77c-5373-a3b5-22f172573a42
-- title:
--   Finite total progeny sets the reverse population to zero even with no finite physical contact
-- statement:
--   An operational level below total progeny has a finite physical inverse and a positive finite population. At and after total progeny the inverse is infinite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_after_finite_progeny_without_physical_contact {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hMeas : Measurable (fun t : Time => Y t w))
    (hBefore : ∀ t : Time, Y t w ≠ 0 ∧ Y t w ≠ ⊤) :
    let A := Clock.occupation Y w
    let L := Progeny.total Y w
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < L → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, L ≤ (s : Mass) → U s = 0) := by sorry
