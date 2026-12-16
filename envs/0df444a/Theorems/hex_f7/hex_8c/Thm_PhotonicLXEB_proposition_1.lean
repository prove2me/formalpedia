-- Prove2me | Theorems.hex_f7.hex_8c.Thm_PhotonicLXEB_proposition_1
-- name    : PhotonicLXEB.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:48.372355+00:00
-- url     : https://prove2.me/theorems/f78c5f2d-c3a1-5975-9c26-32d057bf1fcf
-- title:
--   Proposition 1: Haar second moment of $p_{\rho,U}(\mathbf n)$ via the even projectors $\mathbb P_{2r}$
-- statement:
--   Let $m\ge1$, $\rho\in D(\mathrm{Sym}^n(\mathbb C^m))$ and $\mathbf n\in\mathcal S_{m,n}$. Then
--   $$\mathbb E_{U\sim\mathrm{Haar}(m)}[p_{\rho,U}(\mathbf n)^2]=\sum_{r=0}^{\lfloor n/2\rfloor}\frac{\operatorname{Tr}[\mathbb P_{2r}\rho^{\otimes2}]}{\operatorname{Tr}\mathbb P_{2r}}\operatorname{Tr}\big[\mathbb P_{2r}|\mathbf n\rangle\langle\mathbf n|^{\otimes2}\big].$$
--   The identity is stated in $\mathbb C$ (the left side is the real Haar integral).
--
--   Differences from the source:
--   - encoding: for m = 1 the decomposition (A1) (stated for m ≥ 2) has no S_(2n−2r,2r) summand with r ≥ 1 → the r ≥ 1 terms are 0/0 = 0 (P_{2r} = 0 when m = 1); reason: Lean division convention; the term is absent from the source decomposition, so the sum is the same
--   - encoding: traces of operators on Sym^n(ℂ^m)^{⊗2} → Matrix.trace on (ℂ^m)^{⊗2n} of operators that vanish off Sym^n ⊗ Sym^n; reason: the operators are supported on the subspace, so the traces agree
-- source:
--   arXiv:2604.15258v2, Proposition 1, p. 10

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef

open MeasureTheory Matrix

namespace PhotonicLXEB

/-- **Proposition 1**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 1, Eq. (30), p. 10. For every state `ρ ∈ D(Sym^n(ℂ^m))` and every outcome `n ∈ S_{m,n}`,
`E_{U∼Haar(m)}[p_{ρ,U}(n)²] = Σ_{r=0}^{⌊n/2⌋} Tr[P_{2r} ρ^{⊗2}] / Tr P_{2r} · Tr[P_{2r} |n⟩⟨n|^{⊗2}]`.
(For `m = 1` and `r ≥ 1`, `P_{2r} = 0` and the term is `0/0 = 0`.) -/
theorem proposition_1 (m n : ℕ) (hm : 1 ≤ m) (ρ : Op m n) (hρ : IsSymState ρ)
    (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ((∫ U, (outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin m) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (youngProj m n (2 * r) * otimes ρ ρ).trace / (youngProj m n (2 * r)).trace *
          (youngProj m n (2 * r) * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace := by sorry

end PhotonicLXEB
