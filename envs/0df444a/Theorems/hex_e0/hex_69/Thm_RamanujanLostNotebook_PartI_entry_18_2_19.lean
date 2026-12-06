-- Prove2me | Theorems.hex_e0.hex_69.Thm_RamanujanLostNotebook_PartI_entry_18_2_19
-- name    : RamanujanLostNotebook.PartI.entry_18_2_19
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:00.656568+00:00
-- url     : https://prove2.me/theorems/e069250f-3465-4745-bdec-f44a779e2295
-- title:
--   Companion psi quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qψ(q³)^3/ψ(q)=∑_{n≥1}(n/3)q^n/(1-q^(2n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.19, p. 406, eq. (1.32); (3.62).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_19 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * (n + 1))) ≠ 0) ∧
      thetaPsi (q) ≠ 0 ∧
      q * thetaPsi (q ^ 3) ^ 3 / thetaPsi (q) = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
