-- Prove2me | solution 1 for Novelty.FloatBackwardError.gamma_le_classical
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T02:06:17.019839+00:00
-- url     : https://prove2.me/submissions/5dd54b75-60fb-4601-b754-47bdf02090fd

-- Sol generated from Novelty/FloatBackwardErrorHorner.lean
import Mathlib
import Definitions.hex_ca.hex_b9.Def_Novelty_FloatBackwardErrorHorner

/-!
# Backward-error semantics for rounded polynomial evaluation

This file develops the *semantics* half of the conjecture

> every finite floating-point execution of a polynomial dynamical system that
> avoids overflow and exceptional values can be translated into an exact real
> pseudo-orbit whose local defect is bounded by a compositional expression in the
> unit roundoff and the intermediate magnitudes.

The model of computation is the standard IEEE-754 model *in the absence of
overflow, underflow and exceptional values* (`RoundingModel`): each arithmetic
operation returns the exact result multiplied by `(1 + e)` with `|e| ≤ u`, where
`u` is the unit roundoff (`2^-53` for binary64).  This is exactly the hypothesis
"the execution avoids overflow and exceptional values"; nothing else about the
bit-level format is used, so every conclusion applies verbatim to binary32,
binary64, and to any faithfully-rounded arithmetic.

Main results:

* `hornerFl_backward` — **backward-error semantics**: the rounded Horner
  evaluation of a polynomial with coefficient list `as` at a point `x` is the
  *exact* real evaluation at the same point `x` of a perturbed polynomial whose
  coefficients differ from `as` by at most the relative factor
  `gamma u (2 * as.length) = (1 + u) ^ (2 * as.length) - 1`.
* `hornerFl_forward_defect` — the resulting *local defect certificate*
  `|fl-eval − exact-eval| ≤ gamma u (2 n) * Σ |aᵢ| |x|ᵢ`, a compositional
  expression in the unit roundoff and the intermediate magnitudes.
* `gamma_le_classical` — the classical Higham bound
  `(1+u)^k − 1 ≤ k u / (1 − k u)` whenever `k u < 1`.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): floating-point execution of a polynomial iteration is
not merely "approximately" the real iteration; it is *exactly* a real iteration
of a nearby polynomial, so the correct interface to a shadowing theorem is a
coefficientwise backward-error statement, not a forward error bound.
Experiment (Experimenter): formalize an abstract rounding model and prove the
backward statement by induction on the coefficient list, then *derive* the
forward defect from it.  The derivation succeeded, confirming that the forward
bound carries strictly less information than the backward one.
Analysis (Analyst): the exponent `2 n` (two roundings per Horner step) is forced
by the induction: each step multiplies all previously perturbed coefficients by
`(1+e₁)(1+e₂)`.  A sharper `2i`-graded version is true but the uniform bound is
the one consumed by the shadowing layer.
Critique (Critic): the model is unconditional in `u ≥ 0`; no hypothesis `u < 1`
is needed for the backward statement, and the classical `k u/(1 - k u)` form is
proved separately under its natural hypothesis `k u < 1`.
-- !-- End Lab Notes -- !--
-/

open Novelty.FloatBackwardError

open scoped BigOperators







/-! ### Horner evaluation, exact and rounded -/












/-! ### Sharpness of the defect certificate

The factor `γ_{2n}(u)` is linear in `u` to first order.  The following worst-case
model (every operation rounds *up* by exactly the maximal relative amount) shows
that no bound of order `u²` can hold: the defect really is of size `u` times the
magnitude functional, so the certificate is sharp up to the constant `3`. -/





open Novelty.FloatBackwardError in
theorem solution{u : ℝ} (hu : 0 ≤ u) (k : ℕ) (hk : (k : ℝ) * u < 1) :
    gamma u k ≤ (k : ℝ) * u / (1 - (k : ℝ) * u) := by
  induction k with
  | zero => simp [gamma]
  | succ n ih =>
      have hn : (n : ℝ) * u < 1 := by
        push_cast at hk
        nlinarith [hu, Nat.cast_nonneg (α := ℝ) n]
      have ihn := ih hn
      have hpos : 0 < 1 - (n : ℝ) * u := by linarith
      have hpos' : 0 < 1 - ((n : ℝ) + 1) * u := by push_cast at hk; linarith
      -- `(1+u)^(n+1) - 1 = ((1+u)^n - 1) * (1+u) + u`
      have hstep : gamma u (n + 1) = gamma u n * (1 + u) + u := by
        simp [gamma, pow_succ]; ring
      have hbound : gamma u n * (1 + u) + u
          ≤ ((n : ℝ) * u / (1 - (n : ℝ) * u)) * (1 + u) + u := by
        have h1u : (0:ℝ) ≤ 1 + u := by linarith
        nlinarith [ihn]
      have hfinal : ((n : ℝ) * u / (1 - (n : ℝ) * u)) * (1 + u) + u
          ≤ ((n : ℝ) + 1) * u / (1 - ((n : ℝ) + 1) * u) := by
        have hLHS : ((n : ℝ) * u / (1 - (n : ℝ) * u)) * (1 + u) + u
            = ((n : ℝ) + 1) * u / (1 - (n : ℝ) * u) := by
          field_simp
          ring
        rw [hLHS]
        have hnum : (0:ℝ) ≤ ((n : ℝ) + 1) * u :=
          mul_nonneg (by positivity) hu
        gcongr
        linarith
      have : gamma u (n + 1) ≤ ((n : ℝ) + 1) * u / (1 - ((n : ℝ) + 1) * u) := by
        rw [hstep]; linarith
      simpa using this
