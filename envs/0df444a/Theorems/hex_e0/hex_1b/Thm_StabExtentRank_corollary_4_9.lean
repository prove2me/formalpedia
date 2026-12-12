-- Prove2me | Theorems.hex_e0.hex_1b.Thm_StabExtentRank_corollary_4_9
-- name    : StabExtentRank.corollary_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:45.364054+00:00
-- url     : https://prove2.me/theorems/e01bfc94-6cce-5c28-a38d-4a55a03da0d6
-- title:
--   Corollary 4.9 — uniform operator inequality
-- statement:
--   Let $B(0)=0$ and $B(k)=2^{12\sqrt{k\log_2(2k)}}$ for $k\ge1$ (Definition 4.8). For every $n$, every $k\ge0$ and every operator $A$ on $n$ qubits with $\chi_C(A)\le k$,
--   $$\Lambda_C(A)^2\le B(k)\,2^{-n}\|A\|_F^2.\tag{4.11}$$
--
--   This explicit form implies Theorem 1.2 and drives the consequences of Section 5.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 4.9, p. 18

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 4.9 (Uniform operator inequality; arXiv:2610.06819v1, p. 18). With `B` of
Definition 4.8, every operator `A` on `n` qubits with `χ_C(A) ≤ k` satisfies
`Λ_C(A)² ≤ B(k) 2^{-n} ‖A‖_F²` (eq. (4.11)). -/
theorem corollary_4_9 (n k : ℕ) (A : Op n) (hA : cliffRank A ≤ k) :
    lamC A ^ 2 ≤ boundB k * ((2 : ℝ) ^ n)⁻¹ * frobSq A := by sorry

end StabExtentRank
