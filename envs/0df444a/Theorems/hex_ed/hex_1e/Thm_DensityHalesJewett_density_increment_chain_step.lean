-- Prove2me | Theorems.hex_ed.hex_1e.Thm_DensityHalesJewett_density_increment_chain_step
-- name    : DensityHalesJewett.density_increment_chain_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:09.64613+00:00
-- url     : https://prove2.me/theorems/ed1e6088-99c1-5da1-9213-a914077b9f3a
-- title:
--   Density Hales Jewett: density increment chain step
-- statement:
--   One scheduled density-increment stage either produces an ambient line or advances the nested
--   subspace while preserving the quantitative density invariant.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L299-L340
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L299-L340

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett

theorem DensityHalesJewett.density_increment_chain_step {k R n j : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ → ℕ) (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R →
      incrementBound k (d (t + 1))
        (δ + (t : ℝ) * (Parameters.γ k δ / 2)) ≤ d t)
    (hj : j < R) (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n))
    (hV : δ + (j : ℝ) * (Parameters.γ k δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by sorry
