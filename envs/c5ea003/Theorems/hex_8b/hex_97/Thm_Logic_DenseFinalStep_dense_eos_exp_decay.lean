-- Prove2me | Theorems.hex_8b.hex_97.Thm_Logic_DenseFinalStep_dense_eos_exp_decay
-- name    : Logic.DenseFinalStep.dense_eos_exp_decay
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:26:30.571498+00:00
-- url     : https://prove2.me/theorems/8b977394-6d2a-4e37-b68a-04f334d316ec
-- title:
--   Dense-EOS contraction.
-- statement:
--   **Dense-EOS contraction.**  If the boundary bias evolves by the factorised
--   gradient flow `boundaryDrift` with an EOS vector whose coordinates never fall
--   below scale `c`, the quadratic boundary loss contracts at rate `2 d c²`:
--   *the contraction exponent is linear in the EOS width.*
--
--   ```lean
--   theorem Logic.DenseFinalStep.dense_eos_exp_decay{h d : ℕ} (v : ℝ → Fin h → ℝ) (w : ℝ → Fin h → ℝ)
--       (vstar : Fin h → ℝ) (W : ℝ → Matrix (Fin h) (Fin d) ℝ) (e : ℝ → Fin d → ℝ) {c : ℝ}
--       (hc0 : 0 ≤ c) (hc : ∀ t j, c ≤ |e t j|)
--       (hv : ∀ t i, HasDerivAt (fun s => v s i) (w t i) t)
--       (hflow : ∀ t, w t = boundaryDrift (W t) (e t) (fun i => v t i - vstar i))
--       {t : ℝ} (ht : 0 ≤ t) :
--       boundaryLoss (v t) vstar
--         ≤ boundaryLoss (v 0) vstar * Real.exp (-(2 * ((d : ℝ) * c ^ 2) * t)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/DenseFinalStepBoundaryConditioning.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/DenseFinalStepBoundaryConditioning.lean#L293

-- Thm stub generated from Logic/DenseFinalStepBoundaryConditioning.lean
import Mathlib
import Definitions.hex_ae.hex_46.Def_Logic_DenseFinalStepBoundaryConditioning
/-
# NET-25 / Catalog·Logic — Dense final-step (EOS) inputs: expressivity-invariance and gain

Formal counterpart of the *boundary half* of the NET-25 law
**DENSE-FINAL-STEP-IS-THE-CURE**.

The decisive experimental control of round-net-25 compared two recurrent answer
paths whose cell and head weights are **byte-identical for a fixed seed**, and
which differ in exactly one architectural variable: the dimension `d` of the
learned end-of-sequence (EOS) vector that is fed at the *final carry step*.

| arm                | EOS dim `d` | params  | n=8 full        |
|--------------------|-------------|---------|-----------------|
| `pad384`  s0..s3   | 384         | 335,242 | 1.0000 × 4      |
| `pad384-zeroEOS`   | 20          | 334,878 | 0.7441 / 0.0259 |
| `pos28`   s0/s1    | 28          | 129,830 | 0.0049 / 0.0049 |
| `raw20-192` s0..s6 | 20          | 125,214 | 0.0806 … 0.0020 |

Since the EOS token is a *single learned vector* `e ∈ ℝ^d`, its whole effect on
the cell is the vector `W e ∈ ℝ^h`, where `W` is the (already present) input
matrix restricted to the EOS columns.  This file proves the two facts that
together turn the empirical law into a mechanism statement.

* **Expressivity invariance** (`boundaryBias_surjective`,
  `boundaryBias_range_eq`, `eos_dimension_no_expressivity_gain`):
  for every `d ≥ 1` the reachable set of boundary contributions is *all* of
  `ℝ^h`.  Widening the EOS from 20 to 384 dimensions adds **no** representable
  function.  Hence the measured flip `0.0259 → 1.0000` is provably *not* a
  capacity/expressivity effect — exactly as the identical-weights control
  suggested, and this refutes any capacity-based reading (H1) at the level of
  the boundary pathway.
* **Gain / conditioning** (`boundaryDrift_eq`, `inner_boundaryDrift`,
  `boundary_gain_ge`, `boundary_gain_ge_card`, `boundary_gain_strict_mono_dim`):
  the *dynamics* are not invariant.  Under gradient flow on the factorised
  parameterisation `v = W e`, the induced velocity of the effective boundary
  bias `v` is `v̇ = -(‖e‖² • g + W Wᵀ g)`, i.e. the update is preconditioned by
  the PSD matrix `‖e‖² I + W Wᵀ`.  With per-coordinate initialisation scale `c`
  the gain is at least `d · c² · ‖g‖²`: **linear in the EOS dimension**.

Conclusion, formally: EOS width is invisible to the function class and visible
to the optimiser.  That is precisely the "boundary-step backprop conditioning"
mechanism hypothesis of the paper, here proved at the level of the induced
gradient flow (the remaining, unproven, step is that this gain is what keeps the
digit readout in-distribution at depth).

Companion file: `Logic.DenseFinalStepCarryChain` (transition half).
-/


open Logic.DenseFinalStep

open Finset Matrix

variable {h d : ℕ}

/-! ## The effective boundary bias -/





/-! ## Gradient flow on the factorised boundary bias

With `L` a loss depending on the boundary bias `v = W e` only, write
`g = ∇_v L ∈ ℝ^h`.  The chain rule gives `∇_W L = g eᵀ` and `∇_e L = Wᵀ g`, so
gradient flow is `Ẇ = -g eᵀ`, `ė = -Wᵀ g`, and the induced velocity of `v` is
`v̇ = Ẇ e + W ė`.  We take that expression as the definition and compute it. -/










/-! ## The two halves together -/


/-! ## Gradient flow: exponential contraction at a rate linear in the EOS width

We now close the loop: the `d`-linear gain of `boundary_gain_ge_card` is fed into a
Grönwall argument, giving an explicit contraction rate for the effective boundary
bias and hence an explicit *training-budget* prediction — the sufficient budget
shrinks like `1 / d`.  This is the falsifiable sharpening of the paper's open
item "threshold 28–384 untested". -/

theorem Logic.DenseFinalStep.dense_eos_exp_decay{h d : ℕ} (v : ℝ → Fin h → ℝ) (w : ℝ → Fin h → ℝ)
    (vstar : Fin h → ℝ) (W : ℝ → Matrix (Fin h) (Fin d) ℝ) (e : ℝ → Fin d → ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ t j, c ≤ |e t j|)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (w t i) t)
    (hflow : ∀ t, w t = boundaryDrift (W t) (e t) (fun i => v t i - vstar i))
    {t : ℝ} (ht : 0 ≤ t) :
    boundaryLoss (v t) vstar
      ≤ boundaryLoss (v 0) vstar * Real.exp (-(2 * ((d : ℝ) * c ^ 2) * t)) := by sorry
