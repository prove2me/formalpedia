-- Prove2me | Theorems.hex_f3.hex_38.Thm_FermiLindbladLearn_proposition_A_2
-- name    : FermiLindbladLearn.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:18.724797+00:00
-- url     : https://prove2.me/theorems/f3383dbf-a4c4-5422-9808-0e650a06e265
-- title:
--   Proposition A.2 — coefficient-to-diamond conversion $\|\mathcal L-\mathcal L'\|_\diamond\le2\sum|h_A-h'_A|+2\sum|G_{A,B}-G'_{A,B}|$
-- statement:
--   For two generators $\mathcal L,\mathcal L'\in\mathbb L_k$ with coefficient arrays $(h,G)$, $(h',G')$: $\|\mathcal L-\mathcal L'\|_\diamond\le2\sum_A|h_A-h'_A|+2\sum_{A,B}|G_{A,B}-G'_{A,B}|$ (100). Consequently, there is $C_k$ such that if every coefficient differs by at most $\varepsilon_\chi$, then $\|\mathcal L-\mathcal L'\|_\diamond\le C_km^k\varepsilon_\chi$ (101).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition A.2, p. 34

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Proposition A.2 (Coefficient-to-diamond conversion), arXiv:2610.00448v1, p. 34. For two
generators `L, L' ∈ L_k` with coefficient arrays `(h, G)`, `(h', G')`:
(100) `‖L − L'‖_◇ ≤ 2 Σ_A |h_A − h'_A| + 2 Σ_{A,B} |G_{A,B} − G'_{A,B}|`; and (101) there is `C_k`
such that if every coefficient differs by at most `ε_χ`, then `‖L − L'‖_◇ ≤ C_k m^k ε_χ`. -/
theorem proposition_A_2 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (D D' : Decomp m), IsWitness k D → IsWitness k D' →
      diamond (gen D - gen D') ≤
        2 * ∑ A ∈ hIdx m k, ‖(coeffs (gen D)).1 A - (coeffs (gen D')).1 A‖ +
          2 * ∑ p ∈ GIdx m k, ‖(coeffs (gen D)).2 p.1 p.2 - (coeffs (gen D')).2 p.1 p.2‖) ∧
    ∃ C : ℝ, ∀ (m : ℕ), 1 ≤ m → ∀ (D D' : Decomp m), IsWitness k D → IsWitness k D' →
      ∀ εχ : ℝ, CoeffClose k εχ (coeffs (gen D)) (coeffs (gen D')) →
        diamond (gen D - gen D') ≤ C * (m : ℝ) ^ k * εχ := by sorry

end FermiLindbladLearn
