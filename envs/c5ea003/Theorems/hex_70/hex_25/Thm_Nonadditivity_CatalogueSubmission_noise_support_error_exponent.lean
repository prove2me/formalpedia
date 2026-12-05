-- Prove2me | Theorems.hex_70.hex_25.Thm_Nonadditivity_CatalogueSubmission_noise_support_error_exponent
-- name    : Nonadditivity.CatalogueSubmission.noise_support_error_exponent
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T00:11:28.37423+00:00
-- url     : https://prove2.me/theorems/7025fab8-78af-515c-ae12-797b7f7f2aec
-- title:
--   Exponential bound on the clipped Bell noise-support fraction
-- statement:
--   For a prime $p$, retain each of $m$ coordinates independently with probability $l$. Write $k=\lfloor\sqrt p\rfloor$, $W=\log_2(p/k)>0$, and choose slack $g>0$ with $g/2\le lW$. For a code of dimension $j=\lfloor m(lW-g/2)/\log_2 p\rfloor$, the expected clipped collision bound $\min\{1,(p^j-1)(k/p)^{|T|}\}$ is at most $\exp(-mg^2/(8W^2))+2^{-mg/4}$. This is the scalar noise-support estimate used for the one-use Bell code.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotError.lean#L11

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
open Finset
open scoped Classical

theorem Nonadditivity.CatalogueSubmission.noise_support_error_exponent {p m : ℕ} [Fact p.Prime] (l g : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
    (hg : 0 < g) (hW : 0 < Real.logb 2 ((p:ℝ)/Nat.sqrt p))
    (rate : g/2 ≤ l*Real.logb 2 ((p:ℝ)/Nat.sqrt p)) :
    let W := Real.logb 2 ((p:ℝ)/Nat.sqrt p)
    let j := ⌊(m:ℝ)*(l*W-g/2)/Real.logb 2 p⌋₊
    (∑ b : Fin m → Bool, (∏ i, if b i then l else 1-l) *
      min 1 (((p^j-1 : ℕ):ℝ) * ((Nat.sqrt p:ℝ)/p)^((Finset.univ.filter (fun i => b i)).card))) ≤
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) := by sorry
