-- Prove2me | Theorems.hex_e8.hex_e9.Thm_RamanujanLostNotebook_PartI_entry_6_2_2
-- name    : RamanujanLostNotebook.PartI.entry_6_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:19.972034+00:00
-- url     : https://prove2.me/theorems/e8e9781c-0f00-482c-963a-b1367c4bc3bd
-- title:
--   Symmetry of the normalized G series
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). For |q|<1 with every (−aq;q)_n and (−bq;q)_n nonzero, both defining series converge and P(a,b,λ;q)=P(b,a,λ;q). Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0; ∀ k, 1 + a·q^(k + 1) ≠ 0. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Symmetry `P(a,b,λ)=P(b,a,λ)` agrees; residual ≤ 1.90e-110.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Independent pre-compile audit: Symmetry `P(a,b,λ)=P(b,a,λ)` agrees; residual ≤ 1.90e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.2, p. 146, eq. (6.2.8)–(6.2.9).

import Mathlib
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_6_2_2 (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term b a l q) ∧
    ch6P a b l q = ch6P b a l q := by sorry
end RamanujanLostNotebook.PartI
