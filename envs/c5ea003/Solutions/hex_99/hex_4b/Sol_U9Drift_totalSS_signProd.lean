-- Prove2me | solution 1 for U9Drift.totalSS_signProd
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T08:46:12.435552+00:00
-- url     : https://prove2.me/submissions/e1096fd0-f53d-4463-8b7b-6382c507ff48

-- Sol generated from Probability/U9DriftStratification.lean
import Mathlib
import Definitions.hex_0e.hex_25.Def_Probability_U9DriftLocalDensity
import Definitions.hex_c0.hex_55.Def_Probability_U9DriftStratification
import Theorems.hex_e0.hex_c3.Thm_U9Drift_mean_signProd
import Theorems.hex_d2.hex_8a.Thm_U9Drift_sum_signProd
import Theorems.hex_b6.hex_77.Thm_U9Drift_sum_signProd_sq
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Stratifying the band-9 moduli by quadratic class: an exact variance accounting

Context (experiment 569, paper 216).  `Catalog/Probability/U9DriftLocalDensity.lean` shows
that the multiplicative bias of one modulus across `k` small primes,
`signProd e = ∏ i, (1 + ε i)` with `ε i = ±1` the quadratic characters, has mean `1` and
variance `2 ^ k - 1`: the between-modulus dispersion that forces the cluster bootstrap is
exponentially large.  Conjecture **C1** of `FUTURE_DIRECTIONS.md` (sub-conjecture **A**)
proposed to remove that dispersion by *stratifying* the moduli on the quadratic-class
statistic `∑_{p} χ_p(N)`, i.e. on the number of primes at which `N` is a residue.

This file closes the structural half of that conjecture.

* `U9Drift.strat_ss_decomposition` — the exact one-way ANOVA identity for an arbitrary
  finite population `Ω`, an arbitrary real-valued statistic `f` and an arbitrary
  stratifying map `key : Ω → κ`:
  `totalSS = withinSS + betweenSS`.  No balance assumption: fibres may have any sizes,
  including zero.
* `U9Drift.withinSS_le_totalSS` — hence stratification never increases the residual
  dispersion, and `U9Drift.betweenSS_le_totalSS`.
* `U9Drift.withinSS_eq_zero_of_fiberwise_constant` /
  `U9Drift.betweenSS_eq_totalSS_of_fiberwise_constant` — a statistic that is a function of
  the stratum key has *no* within-stratum dispersion at all.
* `U9Drift.signProd_eq_ite` and `U9Drift.signProd_eq_of_classCount_eq` — the multiplicative
  bias is a function of the quadratic-class count `classCount e = #{i | ε i = +1}` alone.
* `U9Drift.totalSS_signProd` — the population sum of squares of the bias is exactly
  `2 ^ k * (2 ^ k - 1)`, matching `variance_signProd`.
* `U9Drift.classCount_stratification_is_exact` — **the conjecture, proved**: stratifying by
  the quadratic-class count leaves zero within-stratum dispersion, so it accounts for the
  entire `2 ^ k - 1` between-modulus variance.
* `U9Drift.classCount_stratification_beats_coarse` — the accounting is not vacuous: the
  trivial (single-stratum) design leaves *all* of the dispersion unexplained, and for
  `k ≥ 1` that is a strictly positive amount.
-/

open U9Drift

open Finset


variable {Ω : Type*} [Fintype Ω] {κ : Type*} [DecidableEq κ]
















/-! ## Application: the quadratic-class stratification of the multiplicative bias -/






/-- The population mean of the bias over the `2 ^ k` sign patterns is `1`
(`mean_signProd`, restated for the `popMean` of this file). -/
theorem popMean_signProd (k : ℕ) : popMean (fun e : Fin k → Bool => signProd e) = 1 := by
  have hcard : (Fintype.card (Fin k → Bool) : ℚ) = 2 ^ k := by
    simp
  rw [popMean, hcard]
  exact mean_signProd k





open U9Drift in
theorem solution(k : ℕ) :
    totalSS (fun e : Fin k → Bool => signProd e) = 2 ^ k * (2 ^ k - 1) := by
  have hexp : ∀ e : Fin k → Bool, (signProd e - 1) ^ 2
      = signProd e ^ 2 - 2 * signProd e + 1 := by
    intro e; ring
  rw [totalSS, popMean_signProd]
  rw [Finset.sum_congr rfl (fun e _ => hexp e)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_signProd_sq, sum_signProd, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((univ : Finset (Fin k → Bool)).card : ℚ) = 2 ^ k := by
    simp
  rw [hcard, show (4 : ℚ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  ring
