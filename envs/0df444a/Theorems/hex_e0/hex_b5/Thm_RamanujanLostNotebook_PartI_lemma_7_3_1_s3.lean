-- Prove2me | Theorems.hex_e0.hex_b5.Thm_RamanujanLostNotebook_PartI_lemma_7_3_1_s3
-- name    : RamanujanLostNotebook.PartI.lemma_7_3_1_s3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:09:55.310362+00:00
-- url     : https://prove2.me/theorems/e0b5626c-d4e8-4133-bf3c-5389b0095a67
-- title:
--   Odd-character L-value at 3
-- statement:
--   For any real primitive nonprincipal odd character modulo k≥3, the ordered Dirichlet series at s=3, grouped into complete periods, has sum given by the displayed Gauss-sum and character-moment formula. L(3,χ)=2π³i G_χ(k²M₁−M₃)/(3k⁴), where G_χ=∑_{r=1}^{k−1}χ(r)e^{2πir/k} and M_j=∑_{r=1}^{k−1}χ(r)r^j. L(s,χ) is the ordered sum ∑_{n≥1}χ(n)/n^s; complete-period grouping is used at s=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Lemma 7.3.1, p. 187, unnumbered display; (7.3.4)–(7.3.6).

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem lemma_7_3_1_s3 (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    HasSum (fun m : ℕ => (ch07LTerm k χ 3 m : ℂ))
      (2 * (Real.pi : ℂ) ^ 3 * Complex.I / (3 * (k : ℂ) ^ 4) * ch07Gauss k χ * ((k : ℂ) ^ 2 * (ch07Moment k χ 1 : ℂ) - (ch07Moment k χ 3 : ℂ))) := by sorry
end RamanujanLostNotebook.PartI
