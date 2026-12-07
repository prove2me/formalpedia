-- Prove2me | Theorems.hex_dc.hex_6c.Thm_syracuse_ordinary_cycle_low_return_record_dichotomy
-- name    : syracuse_ordinary_cycle_low_return_record_dichotomy
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T20:26:21.748033+00:00
-- url     : https://prove2.me/theorems/dc6c616b-276e-53c3-a7ce-ca430cd0c8a0
-- title:
--   Record-depth dichotomy for ordinary Syracuse cycles above the baseline
-- statement:
--   Keep the setting of the [run dichotomy](https://prove2.me/theorems/3d2768d0-10e1-51e2-94a5-7effe2bfda9e): a word $w$ of positive integers of length $p$ and sum $H$ with $3^p<2^H$, $D=2^H-3^p$ dividing $c(w^{(i)})$ for every rotation, states $X_i=c(w^{(i)})/D\ge2310000$ of an ordinary Syracuse cycle, and $H\ln2-p\ln3>1/(2^{100}p^{75})$. Low run entries and low returns are as there ($X_i\le B_p=2^{100}p^{76}$ at a run entry). Inside a low return starting at the low run entry $i$, call the run entry at offset $t>0$ a *fresh record* if $X_{i+t}$ exceeds every earlier run entry of that return, including its start. Let $h$ be the number of letters $\ge2$ and $\delta=\log_2 3$. Then for every $R\ge0$, either some low return contains more than $R$ fresh records, or
--   $$p\le h\,\delta^{R}\log_2(B_p+1).$$
--
--   For fixed $R$ the second alternative is $h\gg_R p/\log p$. Unlike the run dichotomy, a low return may contain arbitrarily many runs here, as long as only boundedly many of them set a new maximum; a hypothetical cycle with few runs must contain a low return with many nested fresh maxima.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_ordinary_cycle_low_return_record_dichotomy (w : List ℕ) (R : ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbaseline : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3)
    (X : ℕ → ℕ)
    (hX : ∀ m : ℕ, X m = syracuseAffineConstant (w.rotate m) / (2 ^ w.sum - 3 ^ w.length))
    (lowRun : ℕ → Prop)
    (hlow : ∀ i : ℕ, lowRun i ↔ (i < w.length ∧
      2 ≤ w.getD ((i + w.length - 1) % w.length) 0 ∧ X i ≤ 2 ^ 100 * w.length ^ 76)) :
    (∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 0 < t ∧
          2 ≤ w.getD ((i + t + w.length - 1) % w.length) 0 ∧
          ∀ s : ℕ, s < t → 2 ≤ w.getD ((i + s + w.length - 1) % w.length) 0 →
            X (i + s) < X (i + t))).card) ∨
    ((w.length : ℝ) ≤ ((w.filter (fun a => 2 ≤ a)).length : ℝ) * Real.logb 2 3 ^ R *
        Real.logb 2 ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 + 1)) := by
  sorry
