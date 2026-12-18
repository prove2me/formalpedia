-- Prove2me | Theorems.hex_e2.hex_86.Thm_RenyiNonaddAllP_proposition_V_2
-- name    : RenyiNonaddAllP.proposition_V_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:02.98848+00:00
-- url     : https://prove2.me/theorems/e286514d-22d5-5285-b5bf-aa0cfcf982d0
-- title:
--   Proposition V.2 (eigenvalue shuffling): $\mathcal E_{k,r}(X)|v^{\mathrm{asym}}_I\rangle=(N_{k,r}^{-1}\sum_{i\in I}\lambda_i)|v^{\mathrm{asym}}_I\rangle$ and the output spectrum (63)
-- statement:
--   Let $1\le r\le k$, $N_{k,r}=\binom{k-1}{r-1}$, and let $X\in M^{sa}_k$ have spectral decomposition $X=\sum_i\lambda_i|v_i\rangle\langle v_i|$ ($(v_i)$ orthonormal, $\lambda_i$ real). For every $r$-subset $I\subseteq[k]$, with $|v^{\mathrm{asym}}_I\rangle$ the Slater vector (59) of $\{v_i:i\in I\}$,
--   $$\mathcal E_{k,r}(X)|v^{\mathrm{asym}}_I\rangle=\Big(\frac1{N_{k,r}}\sum_{i\in I}\lambda_i\Big)|v^{\mathrm{asym}}_I\rangle,\qquad(62)$$
--   and the output spectrum is the multiset $\{\frac1{N_{k,r}}\sum_{i\in I}\lambda_i:|I|=r\}$ (63).
--
--   Differences from the source:
--   - encoding: E_{k,r} : M_k → B(A^asym_{k,r}), dim A^asym = C(k,r) → antisymChannel k r X = (k/C(k,r)) Π (X ⊗ I^{⊗(r−1)}) Π as a k^r × k^r matrix on (C^k)^{⊗r} (indices Fin r → Fin k), supported on A^asym; reason: the source identifies B(A_ℓ) with operators Y = Π Y Π (Appendix B, p. 20); the extra eigenvalues are 0 and contribute nothing to S_p for p > 0
--   - encoding: spec(E_{k,r}(X)) = {N⁻¹ Σ_{i∈I} λ_i : |I| = r} (multiset on A^asym) → spec (antisymChannel k r X) = that multiset + (k^r − C(k,r)) copies of 0; reason: the zeros are the eigenvalues on the orthogonal complement of A^asym in (C^k)^{⊗r}, introduced by the encoding of B(A^asym)
--   - encoding: eigenvalues of a Hermitian matrix, S_p(ρ) = log Tr ρ^p/(1−p), S_1 = −Tr ρ log ρ → spec = real parts of the charpoly roots (with multiplicity); renyi p ρ = renyiM p (spec ρ) with Real.rpow and Real.negMulLog; reason: for Hermitian matrices the charpoly roots are the real eigenvalues with multiplicity; 0^p = 0 and 0 log 0 = 0 as in the source
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition V.2, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Proposition V.2** (Eigenvalue shuffling; arXiv:2607.15210v2, p. 11). Let `1 ≤ r ≤ k`,
`X = Σ_i λ_i |v_i⟩⟨v_i|` with `(v_i)` orthonormal. For every `r`-subset `I`,
`E_{k,r}(X)|v^asym_I⟩ = (N_{k,r}⁻¹ Σ_{i ∈ I} λ_i)|v^asym_I⟩` (62), `N_{k,r} = C(k−1, r−1)`, and the
output spectrum is the multiset `{N_{k,r}⁻¹ Σ_{i∈I} λ_i : |I| = r}` (63) (plus the eigenvalue `0` on
the orthogonal complement of `A^asym_{k,r}` in `(ℂᵏ)^{⊗r}`). -/
theorem proposition_V_2 (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (X : Matrix (Fin k) (Fin k) ℂ)
    (lam : Fin k → ℝ) (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (hX : X = ∑ i, ((lam i : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i))) :
    (∀ (I : Finset (Fin k)) (hI : I.card = r),
      antisymChannel k r X *ᵥ slater v I hI =
        (((∑ i ∈ I, lam i) / ((k - 1).choose (r - 1) : ℝ) : ℝ) : ℂ) • slater v I hI) ∧
    spec (antisymChannel k r X) =
      (Finset.univ.powersetCard r).val.map
          (fun I : Finset (Fin k) => (∑ i ∈ I, lam i) / ((k - 1).choose (r - 1) : ℝ)) +
        Multiset.replicate (k ^ r - k.choose r) 0 := by sorry

end RenyiNonaddAllP
