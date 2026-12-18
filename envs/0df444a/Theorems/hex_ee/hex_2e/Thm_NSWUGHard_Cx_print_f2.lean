-- Prove2me | Theorems.hex_ee.hex_2e.Thm_NSWUGHard_Cx_print_f2
-- name    : NSWUGHard.Cx.print_f2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:53:22.40248+00:00
-- url     : https://prove2.me/theorems/ee2e83d6-4175-5ba2-bedf-c1dd8860ac45
-- title:
--   The reduction is computable in polynomial time (f2)
-- statement:
--   Fix rationals $\varepsilon$ and $\delta\ge0$, a label count $R$ and a word $w_0$. Some polynomial-time computable map (one-tape Turing machines, `CookPvsNP`) sends the binary encoding of every left- and right-regular unique games instance $L$ with $R$ labels to the binary encoding of the concrete reduction instance (Family 2 instance (with groups and large goods)) built from $L$, $\varepsilon$, $\delta$, or to $w_0$ if $L$ has no edges.
--
--   This is the statement "this instance can be easily constructed in polynomial time since $R$ is a constant" of the proof of Theorem 4.1.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 4.1, p. 14 (instance construction in polynomial time)

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Cx

/-- The reduction is polynomial-time computable: for fixed rationals `ε, δ ≥ 0`, a fixed label count
`R` and a fixed fallback word `w₀`, some polynomial-time map sends the encoding of every bi-regular
unique games instance with `R` labels to the encoding of its reduction (Family 2 instance (with groups and large goods)), or to `w₀` when the
instance has no edges. -/
theorem print_f2 (ε δ : ℚ) (hδ : 0 ≤ δ) (R : ℕ) (w₀ : List Bool) :
    ∃ g : List Bool → List Bool, CookPvsNP.PolyTimeComputable g ∧
      ∀ L : UGInstance, L.R = R → L.IsBiregular →
        g L.enc = if L.E.Nonempty then (L.cF2 ε δ).enc else w₀ := by sorry

end NSWUGHard.Cx
