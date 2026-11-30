-- Prove2me | solution 1 for ProfileForm.tailResidual_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T01:53:33.953432+00:00
-- url     : https://prove2.me/submissions/aff60ca2-2701-4825-83e4-394191e34b4b

-- Sol generated from NumberTheory/ProfileFormHumpLocation.lean
import Mathlib
import Definitions.hex_f9.hex_c3.Def_NumberTheory_ProfileFormHumpLocation
import Definitions.hex_45.hex_02.Def_NumberTheory_ProfileFormResidualPeak

/-!
# Profile form VIII: the hump-location law

Stage-5 result of the cycle: we close the main open conjecture left by
`ProfileFormUniformMixturePeak` (Direction 1 of `FUTURE_DIRECTIONS.md`).

`ProfileFormUniformMixturePeak` exhibited a hump of the uniform-mixture residual
`R(x) = T(x)/M(x)` near `x ≈ 10` for the measured exponent `b = 11/10`, and
observed numerically that the hump sits near `1/(b-1) ≈ 9.6`.  Here that
observation becomes a theorem.

Write `T(x) = (1+x)^{-b}` and `M(x) = (1 - e^{-x})/x`.  Then exactly

  `R(x) = tailResidual b x / (1 - e^{-x})`,   `tailResidual b x = x (1+x)^{-b}`,

and the second factor tends to `1`, so the *shape* of `R` far from the origin is
governed by the elementary function `tailResidual`.  Its logarithmic derivative

  `d/dx log (x (1+x)^{-b}) = 1/x - b/(1+x) = (1 - (b-1)x) / (x(1+x))`

changes sign exactly once, at

  `x* = 1/(b-1)`,

for every `b > 1`.  This gives:

* `tailResidual_strictMonoOn` / `tailResidual_strictAntiOn` — strict increase on
  `[0, x*]`, strict decrease on `[x*, ∞)`;
* `tailResidual_unique_max` — `x*` is the *unique* maximiser on `[0,∞)`;
* `humpLocation_eleven_tenths` — the closed form `x* = 1/(b-1)` is exactly `10`
  at the measured exponent `b = 11/10`, matching the numerically located hump;
* `uniformResidual_hump_confined` — a quantitative transfer to the true
  residual: outside the set where `tailResidual` is within a factor
  `1 - e^{-x₀}` of its maximum, the true residual is strictly below its value at
  `x*`.  So the hump of `R` really is confined near `1/(b-1)`.

The law is a genuine *dichotomy* with the `b = 1` threshold of
`ProfileFormExponentThreshold`: for `b ≤ 1` no such maximiser exists,
`tailResidual` being then increasing throughout (`tailResidual_strictMono_of_le_one`).
So the same exponent-one threshold that decides the total window mass also
decides whether a hump exists at all — and the reported bootstrap interval
`[0.991, 1.218]` straddles it.
-/

open ProfileForm

open Set Filter Topology
















/-! ### Transfer to the true uniform-mixture residual -/










open ProfileForm in
theorem solution(b : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (tailResidual b) ((1 + x) ^ (-b - 1) * (1 - (b - 1) * x)) x := by
  have h1 : (0:ℝ) < 1 + x := by linarith
  have hne : (1 + x) ≠ 0 := ne_of_gt h1
  have hg : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hp : HasDerivAt (fun y : ℝ => (1 + y) ^ (-b)) ((-b) * (1 + x) ^ (-b - 1) * 1) x :=
    (Real.hasDerivAt_rpow_const (p := -b) (Or.inl hne)).comp x hg
  have hmul := (hasDerivAt_id x).mul hp
  convert hmul using 1
  have hsplit : (1 + x) ^ (-b) = (1 + x) ^ (-b - 1) * (1 + x) := by
    rw [← Real.rpow_add_one hne (-b - 1)]; ring_nf
  simp only [id]
  rw [hsplit]; ring
