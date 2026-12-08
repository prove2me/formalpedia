-- Prove2me | Theorems.hex_fe.hex_61.Thm_Noba2018_Periodic_stieltjesNoEndpointAtom
-- name    : Noba2018.Periodic.stieltjesNoEndpointAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:43:04.040643+00:00
-- url     : https://prove2.me/theorems/fe6190ae-e6cd-5d0e-bbdf-67d7db91492e
-- title:
--   Stieltjes no endpoint atom
-- statement:
--   The finite quotient limit precludes an atom at the Stieltjes endpoint.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.stieltjesNoEndpointAtom {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (u : A → ℝ) (hu : Measurable u) (hb : ∀ a, u a ∈ Icc (0:ℝ) 1)
    (R : ℝ → ℝ) (c l : ℝ) (hc : 0 ≤ c)
    (hI : ∀ s > 0, Integrable (fun a => (1+(s-1)*u a)⁻¹) ν)
    (hR : ∀ s > 0, R s = c + ∫ a, (1+(s-1)*u a)⁻¹ ∂ν)
    (hlim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 l)) :
    ν {a | u a = 1} = 0 := by sorry
