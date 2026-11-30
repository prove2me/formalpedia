-- Prove2me | solution 1 for Logic.QRDial.var_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T16:55:39.954959+00:00
-- url     : https://prove2.me/submissions/4c263241-d7b0-409e-b09f-7be6d12e9eaf

-- Sol generated from Logic/QRDialDispersionLaws.lean
import Mathlib
import Definitions.hex_f7.hex_aa.Def_Logic_QRDialDispersionLaws
import Theorems.hex_d1.hex_8f.Thm_Logic_QRDial_sum_sq_dev_cell
/-
# Dispersion accounting for a covariate dial: how much overdispersion can a dial explain?

This file supplies the exact finite-sample laws behind the FACT round-78 experiment
(exp 576, paper 226) in which a per-`N` hit count over 128 balanced bitlen-96 semiprimes
shows a variance-to-mean ratio `D_raw = 7.27` (Poisson would give `1`), and three
small-prime quadratic-residue "dials" are regressed against the per-`N` log rates.

The experiment reports two numbers per dial: a regression `R²` and a *dispersion
reduction* `D-red`.  The pre-registered H1 bar was `R² ≥ 0.25` **and** `D-red ≥ 30%`.
Measured: `R² = 0.0127 / 0.0781 / 0.0565` and `D-red = 0.88% / 14.22% / 9.07%`.

What is proved here is the mathematics that makes those two numbers comparable and that
turns "the dial misses the bar" into a *theorem* about every dial-based recalibration,
not merely about the particular fit that was run:

* `Logic.QRDial.mse_lower_bound` / `Logic.QRDial.mse_ols_eq` — the least-squares residual
  of *any* affine recalibration `y ↦ a + b·s` of a dial `s` is at least
  `var y − cov(y,s)² / var s`, with equality at the OLS coefficients.  So the linear
  explained fraction is exactly the squared correlation `r²`; no re-tuning of the dial's
  slope can do better (`Logic.QRDial.linear_capture_bound`).

* `Logic.QRDial.var_decomposition` — the exact ANOVA identity
  `var = withinVar + betweenVar` for the partition of the sample into the level sets of
  the dial, together with `Logic.QRDial.conditional_mean_optimal`: conditioning on the
  dial's level sets is the *best possible* use of the dial, linear or not.  Hence
  `Logic.QRDial.corr_sq_le_eta_sq`: `r² ≤ η²`, which is why the measured `D-red` (14.22%)
  can and does exceed the linear `R²` (7.81%).

* `Logic.QRDial.disp_reduction_eq_eta_sq` — the dispersion reduction achievable by a dial
  is *exactly* its explained-variance fraction `η²`.  This is the identification that lets
  the two H1 legs be compared at all.

* `Logic.QRDial.poisson_mixture_disp` — under Poisson calibration inside each dial cell,
  `D = 1 + betweenVar / mean`: all overdispersion is between-cell heterogeneity.

* `Logic.QRDial.exp576_residual_dispersion` and
  `Logic.QRDial.exp576_unexplained_excess_fraction` — the certified numeric readings of
  exp 576: from `D_raw = 7.27` and `η² ≤ 0.1422`, the residual dispersion is `≥ 6.23` and
  at least `83%` of the Poisson excess `D − 1` survives the dial, so the H1 bar of `30%`
  is missed by every dial-based recalibration, not just by the fitted one.

Everything is finite-sample and exact; no asymptotics and no distributional assumption
beyond the explicitly stated Poisson-calibration hypothesis.
-/

open Finset

open Logic.QRDial

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## Sample averages, variances, covariances -/















/-! ## Affine recalibration of a dial: the linear capture bound -/









/-! ## Conditioning on the dial's level sets: the ANOVA decomposition -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]




omit [Nonempty ι] in
/-- Summing over cells and then within cells is summing pointwise. -/
lemma sum_cellwise (g : ι → κ) (f : ι → ℝ) : ∑ k, ∑ i ∈ cell g k, f i = ∑ i, f i := by
  simpa [cell] using Finset.sum_fiberwise (Finset.univ : Finset ι) g f

omit [Nonempty ι] in
/-- The cell-dependent version: inside the cell labelled `k` the label may be read off
from the index. -/
lemma sum_cellwise_dep (g : ι → κ) (f : ι → κ → ℝ) :
    ∑ k, ∑ i ∈ cell g k, f i k = ∑ i, f i (g i) := by
  rw [← sum_cellwise g (fun i => f i (g i))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  have hk : g i = k := by simpa [cell] using hi
  rw [hk]

omit [Nonempty ι] in
/-- Summing a cell-indexed quantity over cells is the same as summing it pointwise. -/
lemma sum_over_cells (g : ι → κ) (F : κ → ℝ) :
    ∑ k, (cell g k).card * F k = ∑ i, F (g i) := by
  rw [← sum_cellwise_dep g (fun _ k => F k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Finset.sum_const, nsmul_eq_mul]










/-! ## Dispersion: what a dial can and cannot remove -/





/-! ## Certified numeric readings of exp 576 -/





open Logic.QRDial in
omit [Nonempty ι] in
theorem solution(x : ι → ℝ) (g : ι → κ) :
    var x = withinVar x g + betweenVar x g := by
  have hvar : var x = (∑ i, (x i - avg x) ^ 2) / (Fintype.card ι : ℝ) := by
    simp [var, cov, avg, sq]
  have hw : withinVar x g
      = (∑ i, (x i - cellMean x g (g i)) ^ 2) / (Fintype.card ι : ℝ) := rfl
  have hb : betweenVar x g
      = (∑ i, (cellMean x g (g i) - avg x) ^ 2) / (Fintype.card ι : ℝ) := rfl
  have hsplit : ∑ i, (x i - avg x) ^ 2
      = (∑ i, (x i - cellMean x g (g i)) ^ 2) + ∑ i, (cellMean x g (g i) - avg x) ^ 2 := by
    rw [← sum_cellwise_dep g (fun i k => (x i - cellMean x g k) ^ 2),
      ← sum_cellwise g (fun i => (x i - avg x) ^ 2),
      ← sum_over_cells g (fun k => (cellMean x g k - avg x) ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcm : cellMean x g k = (∑ j ∈ cell g k, x j) / (cell g k).card := rfl
    rw [hcm]
    exact sum_sq_dev_cell (cell g k) x (avg x)
  rw [hvar, hw, hb, hsplit, add_div]
