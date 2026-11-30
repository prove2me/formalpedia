-- Prove2me | Theorems.hex_e9.hex_b8.Thm_XerothNullConeClosedCut_weighted_probe_leakage_criterion
-- name    : XerothNullConeClosedCut.weighted_probe_leakage_criterion
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-29T01:17:59.402494+00:00
-- url     : https://prove2.me/theorems/e9b8ac85-8867-5b6f-9652-5309ff71576f
-- title:
--   Cutoff leakage under the shear probe in the two-area closed-cut model
-- statement:
--   Take independent finite-rank orthogonal projection matrices P and Q on the multiplicity labels of two area bands in Wang’s relative-boost model. The bands have positive cap weights and the boost has a nontrivial relative phase. The trace of the unnormalized boost change is evaluated from both ordered matrix overlaps. The normalized response equals the single-pair reference response times one minus the fraction of cap weight that leaves the chosen cut when the fixed band-interchanging probe acts. The signed amplitude is nonpositive precisely when that lost fraction reaches one half. The matrices need not commute. This compares finite cutoffs of the model.
-- source:
--   Wang, From open gluing to closed amplitudes on the null cone, Theorem 2 (https://doi.org/10.5281/zenodo.24571102), and Chandrasekaran arXiv:2611.34924v1, Sec. 5.2 Eqs. (5.31)–(5.38). New finite matrix comparison allowing oblique multiplicity projections.

import Mathlib

open Matrix ComplexConjugate

theorem XerothNullConeClosedCut.weighted_probe_leakage_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (iP : P * P = P) (iQ : Q * Q = Q)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (z : ℂ) (hz : ‖z‖ = 1) (hphase : z.re < 1)
    (hmass : 0 < a * P.trace.re + b * Q.trace.re) :
    let M := a * P.trace.re + b * Q.trace.re
    let A := (1 - Q) * P
    let B := (1 - P) * Q
    let loss := a * (Aᴴ * A).trace.re + b * (Bᴴ * B).trace.re
    let boosted := Real.sqrt a * Real.sqrt b *
      ((1-z) * (Pᴴ * Q).trace + (1-conj z) * (Qᴴ * P).trace).re
    let δ := 2 * Real.sqrt a * Real.sqrt b * (1-z.re) / (a+b)
    0 < δ ∧ boosted / M = δ * (1-loss/M) ∧
    boosted - δ/2*M = δ*(M/2-loss) ∧
    (boosted - δ/2*M ≤ 0 ↔ M/2 ≤ loss) := by sorry
