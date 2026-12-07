-- Prove2me | Theorems.hex_ec.hex_b6.Thm_RamanujanLostNotebook_PartI_entry_6_6_4_expansion
-- name    : RamanujanLostNotebook.PartI.entry_6_6_4_expansion
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:39.694526+00:00
-- url     : https://prove2.me/theorems/ecb62d8b-cdb1-4253-8ffe-3f86a01c4550
-- title:
--   Displayed expansion of the algebraic approximation
-- statement:
--   The positive-real radical formula g has the eleven inverse-power coefficients in GExpansion; the error after a^(−11) is O(a^(−12)) as a→+∞. The coefficients are [1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760]. Here f(a)=2/(a−1+√((a+1)(a+5))) and g(a)=1/((a−1+√((a+1)(a+5)))/2+((a+3−√((a+1)(a+5)))/(a−1+√((a+1)(a+5))))³). Differs from the printed source: We encode the eleven printed terms as a finite prefix with O(a^(−12)), not an unprinted full coefficient sequence. Independent pre-compile audit: All eleven coefficients of `g`, including `97760`, were independently extracted and agree.
--
--   **Discrepancy from the printed source.** We encode the eleven printed terms as a finite prefix with O(a^(−12)), not an unprinted full coefficient sequence. Independent pre-compile audit: All eleven coefficients of `g`, including `97760`, were independently extracted and agree.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.4, p. 168, eq. (6.6.11).

import Mathlib
import Definitions.hex_b9.hex_be.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxG
import Definitions.hex_a9.hex_83.Def_RamanujanLostNotebook_PartI_ch06_ch6GExpansion

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_4_expansion  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      |ch6ApproxG a - ch6GExpansion a| ≤ C / a ^ 12 := by sorry
end RamanujanLostNotebook.PartI
