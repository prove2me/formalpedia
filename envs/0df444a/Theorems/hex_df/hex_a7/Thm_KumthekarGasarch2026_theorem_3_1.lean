-- Prove2me | Theorems.hex_df.hex_a7.Thm_KumthekarGasarch2026_theorem_3_1
-- name    : KumthekarGasarch2026.theorem_3_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:03:52.063808+00:00
-- url     : https://prove2.me/theorems/dfa78573-0a25-5d38-b5df-43887494bf70
-- title:
--   Theorem 3.1: exact Rado numbers for x - y = aP(z)
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, $a\ge h$, and (3) $P(2a+1)\ge P(a+1)+P(h)$. Then $R_2(x-y=aP(z))=aP(a+1)+W(aP(z),2)$ if and only if no $1\le j\le 2a$ has $|P(j)-P(a+1)|$ odd with $0<|P(j)-P(a+1)|<P(h)-1$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 4, Theorem 3.1

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem theorem_3_1 {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1)) :
    rado2 a P = a * P (a + 1) + vdW2 (fun z => a * P z) ↔
      ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
        P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j := by sorry
end KumthekarGasarch2026
