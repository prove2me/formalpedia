-- Prove2me | Theorems.hex_fd.hex_7a.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_full
-- name    : UnitaryProducts.PaperProof.uniform_clock_integral_full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:19.597154+00:00
-- url     : https://prove2.me/theorems/fd7a488b-0597-5bf9-9cfc-ccb9fbfaf073
-- title:
--   Paper Proof: uniform clock integral full
-- statement:
--   the proof of Theorem 4.2: the full centered-cell integral and each half-cell integral.
--   The two halves agree for an even continuous profile, and the N-1 full cells
--   plus the two endpoint halves have the same weight as N full cells, also at N=1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L129-L156
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L129-L156

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.uniform_clock_integral_full {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t, f (-t) = f t) :
    (∫ s in (((j : ℝ) - 1 / 2) / N)..(((j : ℝ) + 1 / 2) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) ∧
    (∫ s in (((j : ℝ) - 1 / 2) / N)..((j : ℝ) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..0, f t) ∧
    (∫ s in ((j : ℝ) / N)..(((j : ℝ) + 1 / 2) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (0 : ℝ)..(1 / 2), f t) ∧
    (∫ t in (-(1 / 2) : ℝ)..0, f t) = (∫ t in (0 : ℝ)..(1 / 2), f t) ∧
    ((N - 1 : ℕ) : ℝ) * ((1 / N) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t)) +
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..0, f t) +
      (1 / N) * (∫ t in (0 : ℝ)..(1 / 2), f t) =
        (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) := by sorry
