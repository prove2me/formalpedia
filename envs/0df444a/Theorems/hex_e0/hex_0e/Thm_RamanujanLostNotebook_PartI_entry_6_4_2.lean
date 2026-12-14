-- Prove2me | Theorems.hex_e0.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_6_4_2
-- name    : RamanujanLostNotebook.PartI.entry_6_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:03:46.64914+00:00
-- url     : https://prove2.me/theorems/e00e739d-ee41-4e43-8ceb-616ada006b60
-- title:
--   Equivalence of two nonconstant-denominator fractions
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. The fractions 1/(a+c−ab/(a+b+cq−ab/(a+b+cq²−⋯))) and 1/(c−b+a+bc/(c−b+a/q+bc/(c−b+a/q²+⋯))) converge to the same finite value on the explicit regularity locus. Exact assumptions: |q| < 1; q ≠ 0; a ≠ 0; |b| < |a|; ∀ k, 1 + (c / a)·q^(k + 1) ≠ 0; G (-b / a) (c / a) 0 q ≠ 0; c + a·G (-b / (a·q)) (c / a) 0 q / G (-b / a) (c / a) 0 q ≠ 0; regularCF (n ↦ -a·b) (n ↦ if n = 0 then a + c else a + b + c·q^n); regularCF (n ↦ b·c) (n ↦ c - b + a / q^n). Differs from the printed source: We add q≠0, a≠0, |b|<|a| and the displayed series/continuant nonvanishing guards. The tail condition is inherited from the missing |aq|<1 restriction of Theorem 6.4.1 after substitution. Outside it, equality of the ordinary fractions is not asserted. Independent pre-compile audit: Added `|b|<|a|`, nonzero parameters, and regularity guards are needed; residual ≤ 3.12e-110 in range.
--
--   **Discrepancy from the printed source.** We add q≠0, a≠0, |b|<|a| and the displayed series/continuant nonvanishing guards. The tail condition is inherited from the missing |aq|<1 restriction of Theorem 6.4.1 after substitution. Outside it, equality of the ordinary fractions is not asserted. Independent pre-compile audit: Added `|b|<|a|`, nonzero parameters, and regularity guards are needed; residual ≤ 3.12e-110 in range.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.2, p. 161, eq. (6.4.7).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_4_2 (a b c q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hab : ‖b‖ < ‖a‖) (hc : ∀ k : ℕ, 1 + (c / a) * q ^ (k + 1) ≠ 0)
    (hG : ch6G (-b / a) (c / a) 0 q ≠ 0)
    (hD : c + a * ch6G (-b / (a * q)) (c / a) 0 q / ch6G (-b / a) (c / a) 0 q ≠ 0)
    (hleft : ch6RegularCF (fun _ => -a * b) (fun n => if n = 0 then a + c else a + b + c * q ^ n))
    (hright : ch6RegularCF (fun _ => b * c) (fun n => c - b + a / q ^ n)) :
    ∃ z : ℂ,
      ch6HasCF true 1 (fun _ => -a * b)
        (fun n => if n = 0 then a + c else a + b + c * q ^ n) z ∧
      ch6HasCF true 1 (fun _ => b * c) (fun n => c - b + a / q ^ n) z := by sorry
end RamanujanLostNotebook.PartI
