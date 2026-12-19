-- Prove2me | Theorems.hex_f4.hex_bb.Thm_DeliberationMatching_lemma_5_8
-- name    : DeliberationMatching.lemma_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:21.662573+00:00
-- url     : https://prove2.me/theorems/f4bb9309-3861-543d-8f4e-1943d874db2a
-- title:
--   Lemma 5.8 — four-interval partition of $[0,1]$ by $X$ and $Y$ (Table 1)
-- statement:
--   In the quantile view (voters $=[0,1]$ with Lebesgue mass, $X$ nonincreasing and $Y$ nondecreasing step functions):
--
--   (X) if $a=|AC|\le|CA|=1-a$, there is an $A$-optimal matching of $AC=[0,a]$ with $CA=[a,1]$ such that, with $W=W_{AC}$, its $A\succ C$ pairs are $s\mapsto a+W-s$ on $[0,W]$ (the A-win block $[0,W]$ of $AC$ with the A-win block $[a,a+W]$ of $CA$, counter-monotonically), its $A$-loss pairs match $[W,a]$ into $[a+W,1]$, and its unmatched mass lies in $[a+W,1]$ (block lengths $W_{AC}$, $W_{CA}$, $W_{AC}$, $W_{CA}+(1-2|AC|)$ as in Table 1);
--
--   (Y) if $b=|BC|\le|CB|=1-b$, there is a $C$-optimal matching of $BC=[0,b]$ with $CB=[b,1]$ such that, with $W'=W_{CB}$, its $C\succ B$ pairs are $s\mapsto1+b-W'-s$ on $[b-W',b]$ (C-win blocks rightmost), its $C$-loss pairs match $[0,b-W']$ into $[b,1-W']$, and its unmatched mass lies in $[b,1-W']$.
--
--   Differences from the source:
--   - reading: the range [0, 1] can be partitioned into four consecutive intervals that describe the (AC, CA) matching, as shown in Table 1 → existence of an optimal matching (a measure on [0,1]², marginals at most Lebesgue measure) whose favourable part is the counter-monotone pairing of the two A-win blocks of Table 1 and whose loss part and unmatched mass occupy the remaining blocks; reason: the table's roles and lengths are those of such a matching; Remark 5.6 supplies the [0,1] view with X decreasing, Y increasing
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.8 and Table 1, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_b7.hex_f3.Def_DeliberationMatching_QuantileView

set_option autoImplicit false

namespace DeliberationMatching

open MeasureTheory

/-- **Lemma 5.8 (Four-interval partition of `[0, 1]` by `X` and `Y`)** (arXiv:2511.00986v2,
p. 18, Table 1), in the quantile view of Remark 5.6 (voters = `[0, 1]` with Lebesgue mass, `X`
nonincreasing and `Y` nondecreasing step functions).

(X) If `a = |AC| ≤ |CA| = 1 − a`, there is an `A`-optimal matching `π` of `AC = [0, a]` with
`CA = [a, 1]` such that, with `W = W_AC` its `A ≻ C` mass, its `A ≻ C` pairs are `s ↦ a + W − s`
on `[0, W]` (block `[0, W]` with block `[a, a + W]`, counter-monotonically), its `A`-loss pairs
match `[W, a]` into `[a + W, 1]`, and its unmatched mass lies in `[a + W, 1]`.

(Y) If `b = |BC| ≤ |CB| = 1 − b`, there is a `C`-optimal matching `π` of `BC = [0, b]` with
`CB = [b, 1]` such that, with `W' = W_CB` its `C ≻ B` mass, its `C ≻ B` pairs are
`s ↦ 1 + b − W' − s` on `[b − W', b]` (block `[b − W', b]` with block `[1 − W', 1]`), its `C`-loss
pairs match `[0, b − W']` into `[b, 1 − W']`, and its unmatched mass lies in `[b, 1 − W']`. -/
theorem lemma_5_8 (X Y : ℝ → ℝ) (hXmono : AntitoneOn X (Set.Icc 0 1)) (hXstep : IsStepOn01 X)
    (hYmono : MonotoneOn Y (Set.Icc 0 1)) (hYstep : IsStepOn01 Y) :
    (massNonneg X ≤ 1 - massNonneg X →
      ∃ π : Measure (ℝ × ℝ),
        IsQuantileMatching (Set.Icc 0 (massNonneg X)) (Set.Icc (massNonneg X) 1)
          (min (massNonneg X) (1 - massNonneg X)) π ∧
        (∀ π' : Measure (ℝ × ℝ),
          IsQuantileMatching (Set.Icc 0 (massNonneg X)) (Set.Icc (massNonneg X) 1)
            (min (massNonneg X) (1 - massNonneg X)) π' → quantileWins X π' ≤ quantileWins X π) ∧
        ∃ πloss : Measure (ℝ × ℝ),
          π = (volume.restrict (Set.Icc 0 (quantileWins X π))).map
                (fun s => (s, massNonneg X + quantileWins X π - s)) + πloss ∧
          (volume.restrict (Set.Icc 0 (quantileWins X π))).map
                (fun s => (s, massNonneg X + quantileWins X π - s)) {p | X p.1 + X p.2 < 0} = 0 ∧
          πloss {p | 0 ≤ X p.1 + X p.2} = 0 ∧
          πloss.map Prod.fst = volume.restrict (Set.Icc (quantileWins X π) (massNonneg X)) ∧
          πloss.map Prod.snd ≤ volume.restrict (Set.Icc (massNonneg X + quantileWins X π) 1)) ∧
    (massNeg Y ≤ 1 - massNeg Y →
      ∃ π : Measure (ℝ × ℝ),
        IsQuantileMatching (Set.Icc 0 (massNeg Y)) (Set.Icc (massNeg Y) 1)
          (min (massNeg Y) (1 - massNeg Y)) π ∧
        (∀ π' : Measure (ℝ × ℝ),
          IsQuantileMatching (Set.Icc 0 (massNeg Y)) (Set.Icc (massNeg Y) 1)
            (min (massNeg Y) (1 - massNeg Y)) π' → quantileWins Y π' ≤ quantileWins Y π) ∧
        ∃ πloss : Measure (ℝ × ℝ),
          π = (volume.restrict (Set.Icc (massNeg Y - quantileWins Y π) (massNeg Y))).map
                (fun s => (s, 1 + massNeg Y - quantileWins Y π - s)) + πloss ∧
          (volume.restrict (Set.Icc (massNeg Y - quantileWins Y π) (massNeg Y))).map
                (fun s => (s, 1 + massNeg Y - quantileWins Y π - s)) {p | Y p.1 + Y p.2 < 0} = 0 ∧
          πloss {p | 0 ≤ Y p.1 + Y p.2} = 0 ∧
          πloss.map Prod.fst = volume.restrict (Set.Icc 0 (massNeg Y - quantileWins Y π)) ∧
          πloss.map Prod.snd ≤ volume.restrict (Set.Icc (massNeg Y) (1 - quantileWins Y π))) := by sorry

end DeliberationMatching
