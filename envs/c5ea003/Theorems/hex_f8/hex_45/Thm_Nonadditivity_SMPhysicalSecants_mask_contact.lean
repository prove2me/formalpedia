-- Prove2me | Theorems.hex_f8.hex_45.Thm_Nonadditivity_SMPhysicalSecants_mask_contact
-- name    : Nonadditivity.SMPhysicalSecants.mask_contact
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:18.218+00:00
-- url     : https://prove2.me/theorems/f845a66c-aaf3-5243-b70e-d635ba623001
-- title:
--   The moment hypothesis concerns the given input at the sole weight α
-- statement:
--   The moment hypothesis concerns the given input at the sole weight α.
--   The output states in the conclusion are the actual conditional Kraus outputs.
--   The parameter ε is the moment overhead in bits per coordinate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMPhysicalSecants.lean#L34-L63

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_28.hex_b5.Def_CapacityGap_QualitativeParameters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-! The finite secants of the actual mask-channel profile, from a single Weyl moment. -/

open Nonadditivity

open Entropy Contact NonadditiveSingleWeight MaskDerivative PhysicalSprinkling Finset

variable {p N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem Nonadditivity.SMPhysicalSecants.mask_contact (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε v : ℝ} (hv : 0 < v) (hv' : v < 1)
    (radial : (∑ w : Fin N → ZMod p, Q.u^(univ.filter (fun i => w i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W w).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let rate := Real.logb 2 ((p:ℝ)/Q.root)
    let ceiling := Q.l*rate - Real.logb 2 (1+Q.k*Q.u^2)/2 + ε
    mean (deficit P ρ) v / ((N:ℝ)*Real.log 2) ≤
      ceiling+(v-Q.l)*rate + binaryKL v Q.l / Real.log 2 := by sorry
