-- Prove2me | Theorems.hex_f3.hex_1c.Thm_QAlgorithms_Papers_Independent_Gap48_P23_recovery_all_operators
-- name    : QAlgorithms.Papers.Independent.Gap48.P23.recovery_all_operators
-- status  : Proved
-- author  : @Goku
-- created : 2026-10-21T22:36:24.683376+00:00
-- url     : https://prove2.me/theorems/f31cb9ba-580f-4c5f-9b78-4e335c33fb30
-- title:
--   Lemma 3.4.
-- statement:
--   For $n\ge1$, write $\lambda=(n-k,k)$, $0\le k\le\lfloor n/2\rfloor$, $\ell_\lambda=n-2k$, $m_\lambda=\ell_\lambda+1$ and $d_\lambda=\binom nk-\binom n{k-1}$, where $\binom n{-1}=0$. The source vectors $|\lambda,w,i\rangle$ are constructed from the Dicke vector $|s_{\ell_\lambda}(w)\rangle$ followed by $k$ ordered normalized singlets. The same fixed real permutation coefficients are used for every $w$, and are orthonormalized and spanning only at $w=0$. All labels have their actual dependent ranges. Let $Q_\lambda(M)=\det(M)^kT^{n-2k}(M)$, where $T^\ell$ is the explicit normalized-monomial matrix of (C.9). Let $\Gamma$ be the source Schur transform followed by shape measurement and multiplicity trace, and let $\Gamma'$ append $I_{d_\lambda}/d_\lambda$ in each measured sector and apply inverse Schur. Write $\Theta$ for permutation averaging.
--
--   The recovery equality holds on the entire operator algebra:
--   $$\Gamma'\circ\Gamma\circ\Theta=\Theta.$$
--   It is not restricted to product densities.
--
--   This identifies the source-constructed Schur coordinates and their operational use in the majority algorithm.
-- source:
--   Quantum majority vote, arXiv:2211.11729v1, PDF p. 24, Lemma 3.4.

import Definitions.hex_b9.hex_22.Def_QAlgorithms_Papers_Independent_Gap48_P23

noncomputable section

namespace QAlgorithms.Papers.Independent.Gap48.P23

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

-- Exact frozen coordinate helpers; no paper-local redeclarations.

open QAlgorithms.Papers.Independent.Information100.P58 (Word)

open QAlgorithms.Papers.Independent.Information100.P21 (Op)

open QAlgorithms.Papers.Independent.Information100.P63 (tensorPower)

/-- PDF p.24, Lemma 3.4: schurRecovery identity on the full operator algebra. -/
theorem recovery_all_operators (n : ℕ) (hn : 1 ≤ n)
    (alpha : RealSchurCoefficients n) (ha : LawfulCoefficients alpha) :
    schurRecovery alpha ∘ preprocessing alpha ∘ permutationTwirl n = permutationTwirl n := by sorry

end QAlgorithms.Papers.Independent.Gap48.P23

end
