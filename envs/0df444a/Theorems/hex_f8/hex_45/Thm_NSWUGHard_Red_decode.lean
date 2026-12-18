-- Prove2me | Theorems.hex_f8.hex_45.Thm_NSWUGHard_Red_decode
-- name    : NSWUGHard.Red.decode
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:00.49879+00:00
-- url     : https://prove2.me/theorems/f84579c0-3bd5-5ebd-a758-0190bfd6c86b
-- title:
--   Few right nodes have influential coordinates in the NO case (Claims 4.2, 6.1)
-- statement:
--   Let $L$ be a bi-regular unique games instance, $\varepsilon,\tau>0$, $d\ge1$, and suppose no labeling satisfies a $\delta=\varepsilon\tau^2/(8d)$ fraction of the edges. For any functions $f_a:\{0,1,2\}^R\to[0,1]$ ($a\in A$), with $f_b(x)=\mathbb E_{a\in\mathrm{Nbd}(b)}f_a(x\circ\pi_{a,b})$, the set
--   $$B'=\{b\in B:\ \exists i,\ \mathrm{Inf}_i^{\le d}(f_b)>\tau\}$$
--   has $|B'|\le\varepsilon|B|$.
--
--   This is the decoding argument of Claim 4.2 (after Bansal–Khot), which also gives Claim 6.1.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Claim 4.2 and its proof, p. 17; Claim 6.1, p. 21

import Mathlib
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- Decoding (Claims 4.2 / 6.1, after Bansal–Khot): in a bi-regular NO instance with
`δ = ετ²/(8d)`, for any functions `f_a : {0,1,2}^R → [0,1]` at most `ε|B|` right nodes `b` have a
coordinate with `Inf_i^{≤d}(f_b) > τ`. -/
theorem decode (L : UGInstance) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ) (hε0 : 0 < ε)
    (hτ : 0 < τ) (hd : 1 ≤ d) (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1) :
    ((L.goodNodes f d τ).card : ℝ) ≤ ε * (L.nB : ℝ) := by sorry

end NSWUGHard.Red
