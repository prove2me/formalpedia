-- Prove2me | Theorems.hex_f4.hex_7d.Thm_PhotonicLXEB_theorem_4
-- name    : PhotonicLXEB.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:06.601542+00:00
-- url     : https://prove2.me/theorems/f47ddee3-12ca-5062-b7c7-4083e841d536
-- title:
--   Theorem 4: $\operatorname{Tr}[\mathbb P_k\rho^{\otimes2}]$ for the uniformly squeezed $2N$-photon state
-- statement:
--   Let $n=2N$, $1\le d\le m$, $r>0$, and let $\rho$ be the normalized $n$-particle restriction of $d$ single-mode squeezed vacua with common squeezing $r$ (and $m-d$ vacuum modes). Then
--
--   (B49) $\operatorname{Tr}[\mathbb P_k\rho^{\otimes2}]=0$ for every odd $k\le n$, and
--
--   (B50) for $k=2j$, $j=0,\dots,N$,
--   $$\operatorname{Tr}[\mathbb P_{2j}\rho^{\otimes2}]=\frac{2^{2j+1}N!^2}{j!}\binom{2N-2j}{N-j}^2\frac{(2N-j+1)!\,(4N-4j+1)}{(4N-2j+2)!}\,\frac{(\frac{d-1}2)_j(\frac d2+N)_{N-j}}{(\frac d2)_N}.$$
--   The paper quotes this from [89] (same authors, unpublished) without proof.
--
--   Differences from the source:
--   - generalization: ρ is the product of d squeezed states (on d modes) → the d squeezed modes are embedded in any m ≥ d modes, with vacuum on the other m − d; reason: specializes to the source at m = d; Tr[P_k ρ^{⊗2}] = Σ_q c_{k,q} Tr[(Tr_{n−q}ρ)²] (Lemma 1) does not depend on the vacuum modes, and Proposition 5 applies it for d ≤ m
--   - reading: |r⟩ = exp((r/2)[(a†)² − a²])|0⟩ (Eq. (9)) → |r⟩ through its Fock expansion (cosh r)^{−1/2} Σ_k (tanh r)^k √((2k)!)/(2^k k!) |2k⟩; reason: the operator exponential on the infinite-dimensional Fock space is not formalized; this is its standard expansion
--   - reading: "uniform single-mode squeezed states" with an unnamed squeezing parameter → the statement holds for every common squeezing r > 0; reason: the paper fixes an arbitrary r ∈ ℝ₊ (p. 5) and notes the result does not depend on it
--   - encoding: traces of operators on Sym^n(ℂ^m)^{⊗2} → Matrix.trace on (ℂ^m)^{⊗2n} of operators that vanish off Sym^n ⊗ Sym^n; reason: the operators are supported on the subspace, so the traces agree
-- source:
--   arXiv:2604.15258v2, Theorem 4, p. 34

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_cc.hex_bf.Def_PhotonicLXEB_gbs
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

open Matrix

namespace PhotonicLXEB

/-- **Theorem 4**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Theorem 4,
Eqs. (B49)–(B50), p. 34 (quoted from [89]). Let `n = 2N` and let `ρ` be the normalized `n`-particle
restriction of the product of `d` uniform single-mode squeezed states (squeezing `r > 0`), here
embedded in `m ≥ d` modes with vacuum on the others. Then `Tr[P_k ρ^{⊗2}] = 0` for odd `k`, and for
`k = 2j`, `j = 0, …, N`,
`Tr[P_{2j} ρ^{⊗2}] = 2^{2j+1} N!² / j! · C(2N − 2j, N − j)² (2N − j + 1)! (4N − 4j + 1) / (4N − 2j + 2)! ·`
`((d−1)/2)_j (d/2 + N)_{N−j} / (d/2)_N`. -/
theorem theorem_4 (m d N : ℕ) (r : ℝ) (hd : 1 ≤ d) (hdm : d ≤ m) (hr : 0 < r) :
    (∀ k : ℕ, k ≤ 2 * N → Odd k →
      (youngProj m (2 * N) k * otimes (gbsState m d N r) (gbsState m d N r)).trace = 0) ∧
    (∀ j : ℕ, j ≤ N →
      (youngProj m (2 * N) (2 * j) * otimes (gbsState m d N r) (gbsState m d N r)).trace =
        (((2 : ℝ) ^ (2 * j + 1) * (Nat.factorial N : ℝ) ^ 2 / (Nat.factorial j : ℝ) *
            (Nat.choose (2 * N - 2 * j) (N - j) : ℝ) ^ 2 *
            ((Nat.factorial (2 * N - j + 1) : ℝ) * (4 * (N : ℝ) - 4 * j + 1) /
              (Nat.factorial (4 * N - 2 * j + 2) : ℝ)) *
            (poch (((d : ℝ) - 1) / 2) j * poch ((d : ℝ) / 2 + N) (N - j) /
              poch ((d : ℝ) / 2) N) : ℝ) : ℂ)) := by sorry

end PhotonicLXEB
