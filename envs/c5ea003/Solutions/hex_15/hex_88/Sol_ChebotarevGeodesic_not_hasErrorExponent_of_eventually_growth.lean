-- Prove2me | solution 1 for ChebotarevGeodesic.not_hasErrorExponent_of_eventually_growth
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T20:59:16.83291+00:00
-- url     : https://prove2.me/submissions/b8b5dab4-959b-4f09-aabe-5c90f812e918

-- Sol generated from Shared/ChebotarevGeodesicTransfer.lean
import Mathlib
import Definitions.hex_c4.hex_7e.Def_Shared_ChebotarevGeodesic
import Definitions.hex_d4.hex_62.Def_Shared_ChebotarevGeodesicOptimal
import Definitions.hex_60.hex_64.Def_Shared_ChebotarevGeodesicTransfer
/-
# Chebotarev geodesic theorem: transfer, obstruction, and converse

A fourth research cycle built on `Shared.ChebotarevGeodesic`,
`Shared.ChebotarevGeodesicSharpness` and `Shared.ChebotarevGeodesicOptimal`.

The previous cycles produced the exponent calculus, the invertible-transform reduction
(the abstract form of the paper's reduction of the non-split case to the split case), the
structure theorem `exponentSet = Ici (optimalExponent)`, and sharpness examples.  This file
resolves, inside that framework, three of the conjectures that were left open:

* **C1 (transport of the whole exponent set).**  An invertible transform of a family of
  counting functions does not merely transfer one admissible exponent: it induces an
  *equality of joint exponent sets*, hence of joint optimal exponents
  (`jointExponentSet_transform`, `jointOptimalExponent_transform`).

* **C2 (a rank obstruction).**  The invertibility hypothesis is not an artefact of the proof.
  For a *singular* transform there are families whose transforms are exact and whose
  individual optimal exponents are arbitrarily large (`singular_transform_no_transfer`,
  `det_zero_no_transfer`), and in fact the transfer principle holds for a matrix `A`
  **iff** `det A ≠ 0` (`transfer_iff_det_ne_zero`).

* **C3 (log powers are invisible).**  `optimalExponent (M + K x^θ log^k x) M = θ` exactly
  (`optimalExponent_log_pow`): the `ε` in "`25/36 + ε`" hides log powers and nothing more.

* **C5 (a converse Chebotarev principle).**  If the class-counting functions dominate their
  main terms then the single aggregate estimate implies all the individual ones
  (`hasErrorExponent_of_nonneg_summands`, `chebotarev_converse`), and the positivity
  hypothesis cannot be dropped (`cancellation_counterexample`).

Supporting the above, the sharpness machinery of cycle 3 is upgraded from "growth for all
`x ≥ 1`" to "growth eventually", which is what genuine oscillation estimates provide.
-/


open Finset Filter Set
open scoped Topology

open ChebotarevGeodesic

/-! ## 0.  Robustness of the exponent predicate -/


/-! ### Eventual growth suffices for sharpness

`not_hasErrorExponent_of_growth` requires the lower bound `c x^β ≤ |π − M|` for *all* `x ≥ 1`.
Oscillation estimates only ever hold for large `x`; we upgrade the three sharpness statements
accordingly. -/





/-! ## 1.  C1: an invertible transform transports the whole exponent set -/


variable {ι : Type*} [Fintype ι] [DecidableEq ι]










/-! ## 2.  C2: the rank obstruction -/





/-! ## 3.  C3: powers of the logarithm do not move the optimal exponent -/



/-! ## 4.  C5: a converse Chebotarev principle -/




/-! ## 5.  Synthesis for the setting of the paper -/



/-! ## 6.  C4: a quantitative equidistribution rate -/




open ChebotarevGeodesic in
theorem solution{π M : ℝ → ℝ} {θ β c : ℝ} (hc : 0 < c)
    (hlt : θ < β) (hgrow : ∀ᶠ x in atTop, c * x ^ β ≤ |π x - M x|) :
    ¬ HasErrorExponent π M θ := by
  intro h
  set ε := (β - θ) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, hC, X, hX, hb⟩ := h ε hε
  have hpos : 0 < β - (θ + ε) := by rw [hεdef]; linarith
  have hbig : Tendsto (fun x : ℝ => x ^ (β - (θ + ε))) atTop atTop := tendsto_rpow_atTop hpos
  obtain ⟨x, hxg, hx1, hxX, hxbig⟩ :
      ∃ x : ℝ, c * x ^ β ≤ |π x - M x| ∧ 1 ≤ x ∧ X ≤ x ∧ C / c < x ^ (β - (θ + ε)) := by
    obtain ⟨x, hx⟩ := (hgrow.and ((hbig.eventually_gt_atTop (C / c)).and
      ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop X)))).exists
    exact ⟨x, hx.1, hx.2.2.1, hx.2.2.2, hx.2.1⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have h1 : c * x ^ β ≤ C * x ^ (θ + ε) := le_trans hxg (hb x hxX)
  have hsplit : x ^ β = x ^ (β - (θ + ε)) * x ^ (θ + ε) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hxe : (0 : ℝ) < x ^ (θ + ε) := Real.rpow_pos_of_pos hx0 _
  rw [hsplit] at h1
  have h2 : c * x ^ (β - (θ + ε)) ≤ C :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1) hxe
  rw [div_lt_iff₀ hc] at hxbig
  nlinarith
