-- Prove2me | Theorems.hex_f4.hex_a1.Thm_DeletionCode_TorusHaar_forall_mem_measure
-- name    : DeletionCode.TorusHaar.forall_mem_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:36:48.4389+00:00
-- url     : https://prove2.me/theorems/f4a13e07-0ecb-45cd-b327-51f1c572f888
-- title:
--   Torus Haar: forall mem measure
-- statement:
--   A pointwise form of `preimage_rectangle` convenient for simultaneous survival events.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TorusHaar.lean#L86-L95
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TorusHaar.lean#L86-L95

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.Basic
import Definitions.hex_75.hex_62.Def_DeletionCode_TorusHaar
set_option autoImplicit true
open DeletionCode DeletionCode.TorusHaar
open MeasureTheory ProbabilityTheory
open scoped BigOperators
attribute [local instance] DeletionCode.TorusHaar._p2m_local_instance_196a2ea6bd_18
variable {I J : Type*} [Fintype I] [Fintype J]

theorem DeletionCode.TorusHaar.forall_mem_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → (J → UnitAddCircle)} (hf : MeasurePreserving f μ volume)
    (A : J → Set UnitAddCircle) (hA : ∀ j, MeasurableSet (A j)) :
    μ {x | ∀ j, f x j ∈ A j} = ∏ j, volume (A j) := by sorry
