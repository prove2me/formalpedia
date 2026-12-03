-- Prove2me | solution 1 for Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:04.855693+00:00
-- url     : https://prove2.me/submissions/362565b8-73ef-4616-bc02-80a714e6e18b

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Definitions.hex_61.hex_30.Def_Exchangeability_DeFinetti_ViaMartingale_ShiftOperations

open Exchangeability.DeFinetti.ViaMartingale

theorem solution
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (x : Ω → α) (t : Ω → ℕ → α) :
    MeasurableSpace.comap (consRV x t) inferInstance =
      MeasurableSpace.comap x inferInstance ⊔
        MeasurableSpace.comap t inferInstance := by
  rw [show MeasurableSpace.comap (consRV x t) inferInstance =
      ⨆ n : ℕ, MeasurableSpace.comap (fun ω => consRV x t ω n) inferInstance by
    exact MeasurableSpace.comap_process_pi (fun n ω => consRV x t ω n)]
  rw [show MeasurableSpace.comap t inferInstance =
      ⨆ n : ℕ, MeasurableSpace.comap (fun ω => t ω n) inferInstance by
    exact MeasurableSpace.comap_process_pi (fun n ω => t ω n)]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => exact le_sup_left
    | succ n =>
      exact (le_iSup (fun k : ℕ =>
        MeasurableSpace.comap (fun ω => t ω k) inferInstance) n).trans le_sup_right
  · refine sup_le ?_ (iSup_le fun n => ?_)
    · exact le_iSup (fun n : ℕ =>
        MeasurableSpace.comap (fun ω => consRV x t ω n) inferInstance) 0
    · exact le_iSup (fun k : ℕ =>
        MeasurableSpace.comap (fun ω => consRV x t ω k) inferInstance) (n + 1)
