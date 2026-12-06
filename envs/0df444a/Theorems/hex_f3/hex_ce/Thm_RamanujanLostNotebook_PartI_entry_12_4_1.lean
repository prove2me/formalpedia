-- Prove2me | Theorems.hex_f3.hex_ce.Thm_RamanujanLostNotebook_PartI_entry_12_4_1
-- name    : RamanujanLostNotebook.PartI.entry_12_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:53.162647+00:00
-- url     : https://prove2.me/theorems/f3ceafa6-71fe-438b-a25b-9a611e15c239
-- title:
--   Bailey transformation for bilateral odd-pole sums
-- statement:
--   Let q be complex with 0<|q|<1, and let a be a nonzero complex number. Conventions: ramanujanTheta(x,y)=∑_{k∈ℤ}x^(k(k+1)/2)y^(k(k−1)/2); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℤ, (1 - (a * (q ^ ((2 * n) + 1)))) ≠ 0; ∀ n : ℤ, (1 - (q ^ ((2 * n) + 1))) ≠ 0; ((thetaPhi ((-q))) * (ramanujanTheta (((-a) * q)) (((-q) / a)))) ≠ 0. Put s0(n)=((((-1) ^ n) * (q ^ ((n + 1) ^ 2))) / (1 - (a * (q ^ ((2 * n) + 1))))) (n∈ℤ); s1(n)=(((((-1) ^ n) * (a ^ n)) * (q ^ ((n + 1) ^ 2))) / (1 - (q ^ ((2 * n) + 1)))) (n∈ℤ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, (S0 / (thetaPhi ((-q)))) = (S1 / (ramanujanTheta (((-a) * q)) (((-q) / a)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. We use 0<|q|<1 because integer powers in bilateral denominators require q≠0; the possible removable q=0 limit is not asserted. The printed phrase allowing any complex a includes a=0 and pole parameters; a≠0 and the displayed denominator guards are required here. For example at q=1/5, a=5 makes the n=0 denominator vanish. These restrictions are ours; they correct the printed unrestricted parameter wording, without changing the formula on its regular locus.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. We use 0<|q|<1 because integer powers in bilateral denominators require q≠0; the possible removable q=0 limit is not asserted. The printed phrase allowing any complex a includes a=0 and pole parameters; a≠0 and the displayed denominator guards are required here. For example at q=1/5, a=5 makes the n=0 denominator vanish. These restrictions are ours; they correct the printed unrestricted parameter wording, without changing the formula on its regular locus.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.1, p. 273, eq. (12.4.2).

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_4_1 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℤ, (1 - (a * (q ^ ((2 * n) + 1)))) ≠ 0)
    (hd1 : ∀ n : ℤ, (1 - (q ^ ((2 * n) + 1))) ≠ 0)
    (hd2 : ((thetaPhi ((-q))) * (ramanujanTheta (((-a) * q)) (((-q) / a)))) ≠ 0) :
    let s0 : ℤ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ ((n + 1) ^ 2))) / (1 - (a * (q ^ ((2 * n) + 1)))))
    let s1 : ℤ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (a ^ n)) * (q ^ ((n + 1) ^ 2))) / (1 - (q ^ ((2 * n) + 1))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℤ, s0 n) / (thetaPhi ((-q)))) = ((∑' n : ℤ, s1 n) / (ramanujanTheta (((-a) * q)) (((-q) / a)))) := by sorry
end RamanujanLostNotebook.PartI
