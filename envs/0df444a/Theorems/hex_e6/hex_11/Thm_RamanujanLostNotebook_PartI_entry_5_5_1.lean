-- Prove2me | Theorems.hex_e6.hex_11.Thm_RamanujanLostNotebook_PartI_entry_5_5_1
-- name    : RamanujanLostNotebook.PartI.entry_5_5_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:05:14.482416+00:00
-- url     : https://prove2.me/theorems/e6110939-73ef-47cd-8ca5-e8766ef2a834
-- title:
--   Finite contraction with quadratic q powers
-- statement:
--   Differs from the printed source: We preserve the finite identity as equality of its canonical pairs, and additionally state value equality on the nonzero-denominator domain. This avoids relying on totalized nested division at poles; the print gives no exceptional-parameter conditions. This representation choice is ours.
--   For b₀+K(c_j/b_j), canonical continuants have P_-1=1,P_0=b₀,Q_-1=0,Q_0=1 and P_n=b_n P_(n-1)+c_n P_(n-2), Q_n=b_n Q_(n-1)+c_n Q_(n-2), n≥1. Indices start at 1. For all complex a,q and every positive n, the canonical pair of 1+aq/(1+a²q⁴/(...+a²q^(4(n−1))/1)) equals the canonical pair of the left paired fraction with numerators 1,−aq,aq,…,−aq^(2n−1),aq^(2n−1). On their common nonzero denominator domain the values agree; n=1 gives 1+aq.
--
--   **Discrepancy from the printed source.** We preserve the finite identity as equality of its canonical pairs, and additionally state value equality on the nonzero-denominator domain. This avoids relying on totalized nested division at poles; the print gives no exceptional-parameter conditions. This representation choice is ours.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.1, p. 140, eq. (5.5.1).

import Mathlib
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_da.hex_da.Def_RamanujanLostNotebook_PartI_ch05_ch05PairNumer
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_5_1 (a q : ℂ) (n : ℕ) (hn : 0 < n) :
    let leftNumer : ℕ → ℂ := fun j => if j ≤ 1 then a * q else a ^ 2 * q ^ (4 * (j - 1))
    let rightNumer := ch05PairNumer (fun j => a * q ^ (2 * j - 1))
    ch05P 1 leftNumer (fun _ => 1) n = ch05P 0 rightNumer (fun _ => 1) (2 * n + 1) ∧
    ch05Q 1 leftNumer (fun _ => 1) n = ch05Q 0 rightNumer (fun _ => 1) (2 * n + 1) ∧
    (ch05Q 1 leftNumer (fun _ => 1) n ≠ 0 →
      ch05P 1 leftNumer (fun _ => 1) n / ch05Q 1 leftNumer (fun _ => 1) n =
        ch05P 0 rightNumer (fun _ => 1) (2 * n + 1) /
          ch05Q 0 rightNumer (fun _ => 1) (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartI
