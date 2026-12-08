-- Prove2me | Theorems.hex_f0.hex_6c.Thm_QMAQCMASpecForr_theorem_12_2
-- name    : QMAQCMASpecForr.theorem_12_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:27.177111+00:00
-- url     : https://prove2.me/theorems/f06cd793-7d84-5f5b-9298-edb598e67fb5
-- title:
--   Theorem 12.2 (corrected: K_x = Z̃^{1−x}X̃^x in (97)) (p. 59): sandwiching theorem
-- statement:
--   There is an absolute constant $C$ such that for every $T$-query algorithm and every $\iota>0$ there are integers $r\le Cn^2T^5L_T^3L_\iota^2$ and $R\le Cn^3T^6L_T^4L_\iota^3$ ($L_T=\max(1,\ln T)$, $L_\iota=\max(1,\ln(1/\iota))$) with $\||\psi_{PQ}\rangle-|\tilde\psi_{R,r}\rangle\|\le\iota$ (117).
--
--   Differences from the source:
--   - reading: O(n^2 T^5 ln^3(T) ln^2(1/iota) and n^3 T^6 ln^4(T) ln^3(1/iota)) → at most C * n^2 T^5 ln^3(T) ln^2(1/iota) and n^3 T^6 ln^4(T) ln^3(1/iota) with one absolute constant C, ln x replaced by max(1, ln x); reason: Section 5.1 defines O(.) for one-variable functions only; the constant must not depend on the other parameters (it is applied uniformly in the proofs)
--   - encoding: |psi_PQ> given by the expansion (99) → the product form (96) O A ... O A |0>|init>; reason: p. 54: (99) is the expansion of the state (96)
--   - correction: (97): K_x = (Z~^{1-x} + X~^x) → K_0 = Z~, K_1 = X~ (the product Z~^{1-x} X~^x); reason: evidence: only the product makes (97) equal to (92), which has Z~ (x)E_0 + X~ (x)E_1
--   - reading: products prod_{i=1}^{|b|} of the per-query factors (Section 5.1: i = 1 leftmost) → ordered as the queries act (the factor of the first query rightmost); reason: the order for which (99) is the expansion of (96); factors on the same U_y anticommute, so the order matters
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
--   - encoding: the algorithm's unitary A → a unitary matrix on {0,1} x {0,1}^n x W, W finite; reason: Part IV, p. 54
-- source:
--   arXiv:2511.09551v2, Theorem 12.2, p. 59

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 12.2 (Sandwiching theorem)** (arXiv:2511.09551v2, p. 59). There is an absolute
constant `C` such that for every `T`-query algorithm and every `ι > 0` there are integers
`r ≤ C n² T⁵ L_T³ L_ι²` and `R ≤ C n³ T⁶ L_T⁴ L_ι³` (`L_T = max(1, ln T)`,
`L_ι = max(1, ln(1/ι))`) with `‖|ψ_PQ⟩ − |ψ̃_{R,r}⟩‖ ≤ ι` (117). -/
theorem theorem_12_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ T : ℕ), 1 ≤ n → 1 ≤ ℓ → 1 ≤ T → ∀ ι : ℝ, 0 < ι →
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]
        (A : Matrix (Reg n W) (Reg n W) ℂ), A ∈ Matrix.unitaryGroup (Reg n W) ℂ →
        ∃ r R : ℕ,
          (r : ℝ) ≤ C * (n : ℝ) ^ 2 * (T : ℝ) ^ 5 * (max 1 (Real.log T)) ^ 3 *
            (max 1 (Real.log (1 / ι))) ^ 2 ∧
          (R : ℝ) ≤ C * (n : ℝ) ^ 3 * (T : ℝ) ^ 6 * (max 1 (Real.log T)) ^ 4 *
            (max 1 (Real.log (1 / ι))) ^ 3 ∧
          vnorm (psiPQ (ℓ := ℓ) A T - psiTilde (T := T) A (R : ℝ) (r : ℝ)) ≤ ι := by sorry

end QMAQCMASpecForr
