-- Prove2me | Theorems.hex_dd.hex_97.Thm_RecoveryStorage3SUM_Tradeoff_power_sum_convolution
-- name    : RecoveryStorage3SUM.Tradeoff.power_sum_convolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:19:49.535457+00:00
-- url     : https://prove2.me/theorems/dd972134-ce23-56b6-9308-eb376cbfbe6b
-- title:
--   Section 5.3, generalized: $U_e(r)=\sum_u\sum_k\binom ek S_k[u]T_{e-k}[r-u]$
-- statement:
--   Power sums of a residue class as cyclic convolutions, for every exponent. This generalizes the formulas for $U_0,U_1,U_2$ in Section 5.3 (p.15).
--
--   Let $A,B$ be finite sets of integers, $p\ge1$ a modulus, $r\in[p]=\{0,\dots,p-1\}$ a residue, and $e\ge0$ an integer. For $u\in[p]$ and $k\ge0$ let
--   $$S_k[u]=\sum_{a\in A,\ a\equiv_p u}a^k,\qquad T_k[u]=\sum_{b\in B,\ b\equiv_p u}b^k$$
--   be the $k$-th power sums of the elements of $A$, respectively $B$, of residue $u$. The class of $r$ is the set of pairs $(a,b)\in A\times B$ with $a+b\equiv_p r$. Then
--
--   $$\sum_{\substack{(a,b)\in A\times B\\ a+b\equiv_p r}}(a+b)^e=\sum_{u\in[p]}\ \sum_{k=0}^{e}\binom ek\,S_k[u]\,T_{e-k}\bigl[(r-u)\bmod p\bigr].$$
--
--   For $e=0,1,2$ these are the three displayed formulas for $U_0(r),U_1(r),U_2(r)$ that the certification check of Section 5.3 uses to compute $\Phi(c)=U_2(r)-2cU_1(r)+c^2U_0(r)$. For general $e$, every moment of the sums in a residue class is a sum of $e+1$ cyclic convolutions of residue power sums. All these moments, for all $r\in[p]$, can therefore be computed with $O(e)$ FFTs of order $p$.
--
--   **Formalization Note** Residues are integer remainders `% p`, and $(r-u)\bmod p$ is taken in $\mathbb Z$, so it lies in $[p]$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('Computing the check': formulas for U_0(r), U_1(r), U_2(r) via S_e[u], T_e[u]), p.15; generalized to all exponents e

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of the three convolution formulas for `U_0, U_1, U_2` in Section 5.3, p.15,
to every exponent `e`: the `e`-th power sum `U_e(r) = ∑ (a + b)^e` over the class of `r`
(pairs `(a, b) ∈ A × B` with `a + b ≡ r (mod p)`) equals
`∑_{u ∈ [p]} ∑_{k ≤ e} C(e,k) S_k[u] T_{e-k}[(r - u) mod p]`, where `S_k[u]` (resp. `T_k[u]`) is
the sum of `a^k` over `a ∈ A` (resp. `b^k` over `b ∈ B`) of residue `u`. -/
theorem power_sum_convolution (A B : Finset ℤ) (p r e : ℕ) (hp : 0 < p) (hr : r < p) :
    ∑ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % (p : ℤ) = r), (x.1 + x.2) ^ e =
      ∑ u ∈ Finset.range p, ∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) *
        ((∑ a ∈ A.filter (fun a => a % (p : ℤ) = u), a ^ k) *
          (∑ b ∈ B.filter (fun b => b % (p : ℤ) = ((r : ℤ) - u) % p), b ^ (e - k))) := by sorry

end RecoveryStorage3SUM.Tradeoff
