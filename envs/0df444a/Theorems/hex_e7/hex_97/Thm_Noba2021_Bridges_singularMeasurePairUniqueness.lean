-- Prove2me | Theorems.hex_e7.hex_97.Thm_Noba2021_Bridges_singularMeasurePairUniqueness
-- name    : Noba2021.Bridges.singularMeasurePairUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:19:31.210067+00:00
-- url     : https://prove2.me/theorems/e797cf30-cb36-5b1c-acec-a2c7e2800e5a
-- title:
--   Uniqueness of a mutually singular measure pair
-- statement:
--   Two mutually singular measure pairs with equal difference, stated without subtracting infinite measures, have identical positive and negative components.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem component_le {α : Type} [MeasurableSpace α] {μ ν ρ τ : Measure α}
    (h : μ + τ = ρ + ν) (hs : μ ⟂ₘ ν) : μ ≤ ρ := by
  obtain ⟨s,hsm,hμ,hν⟩ := hs
  refine Measure.le_iff.mpr (fun e he => ?_)
  have hE : MeasurableSet (e ∩ sᶜ) := he.inter hsm.compl
  have hS : μ (e ∩ s) = 0 := measure_mono_null inter_subset_right hμ
  have hC : ν (e ∩ sᶜ) = 0 := measure_mono_null inter_subset_right hν
  have heq : μ (e ∩ sᶜ) + τ (e ∩ sᶜ) = ρ (e ∩ sᶜ) := by
    have hh := congrArg (fun m : Measure α => m (e ∩ sᶜ)) h
    simpa [Measure.add_apply,hC] using hh
  have hμe : μ e = μ (e ∩ sᶜ) := by
    calc
      μ e = μ ((e ∩ s) ∪ (e ∩ sᶜ)) := congrArg μ (inter_union_compl e s).symm
      _ = μ (e ∩ sᶜ) := by
        rw [measure_union (disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)) hE, hS, zero_add]
  rw [hμe]
  calc
    μ (e ∩ sᶜ) ≤ μ (e ∩ sᶜ) + τ (e ∩ sᶜ) := le_self_add
    _ = ρ (e ∩ sᶜ) := heq
    _ ≤ ρ e := measure_mono inter_subset_left

theorem Noba2021.Bridges.singularMeasurePairUniqueness {α : Type} [MeasurableSpace α] (μ ν ρ τ : Measure α)
    (h : μ + τ = ρ + ν) (h1 : μ ⟂ₘ ν) (h2 : ρ ⟂ₘ τ) :
    μ = ρ ∧ ν = τ := by sorry
