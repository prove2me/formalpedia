-- Prove2me | Theorems.hex_e3.hex_8c.Thm_AdvFTQC_Codes_lemma_4_5
-- name    : AdvFTQC.Codes.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:38.94473+00:00
-- url     : https://prove2.me/theorems/e38c1fcf-343a-5e8e-bafe-32b6f818a527
-- title:
--   Lemma 4.5 — $d_X\ge\prod_i(\ell_i-k_i+1)$ when the low-degree polynomials $g_S$ vanishing on small $S\subseteq E$ do not vanish on $A$
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $u$ a positive integer, and $(\ell_i,A_i,E_i,\beta_i)_{i\in[u]}$ data as in Definition 4.1, with $k_i=|A_i|$, $E=E_1\times\dots\times E_u$ and $A=A_1\times\dots\times A_u$. Let $C$ be the code $C(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$ and $b=\prod_{i\in[u]}(\ell_i-k_i+1)$.
--
--   1. For every subset $S\subseteq E$ of size $|S|<b$ there is a nonzero polynomial $g_S\in F[X_1,\dots,X_u]^{\prod_i[0,\ell_i-k_i]}_S$. Such a polynomial has each individual $X_i$-degree at most $\ell_i-k_i$ and vanishes at every point of $S$.
--   2. For every $S\subseteq E$ with $|S|<b$, let $g_S$ be such a nonzero polynomial. If $g_S(a)\ne0$ for every such $S$ and every point $a\in A$, then $C$ has X-distance $d_X\ge b$.
--
--   Differences from the source:
--   - encoding: $[u]$ with $u$ a positive integer → `Fin u` with `0 < u`; reason: relabelling; same instances.
--   - encoding: the family $(g_S)_{S\subseteq E,\ |S|<b}$ → a function `g` from finite sets of points of `∀ i, E i` to polynomials, constrained only on sets of size below $b$; $\prod_i[0,\ell_i-k_i]$ → `Set.univ.pi (fun i => Set.Icc 0 (ℓᵢ - kᵢ))` in $\mathbb R^u$; reason: the values of `g` on larger sets are never used; same instances.
--   - encoding: $d_X$ → `xDistance` in `ℕ∞` (a minimum over the empty set is `⊤`); reason: the paper's minimum with the convention $\min\emptyset=\infty$; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 4.5, p. 36

import Mathlib
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

namespace AdvFTQC.Codes

/-- **Lemma 4.5** (arXiv:2608.16857v2, p. 36). Define all variables as in Definition 4.1, with
`kᵢ = |Aᵢ|`, and let `b = ∏_{i ∈ [u]} (ℓᵢ − kᵢ + 1)`.
(1) For every subset `S ⊆ E` of size `|S| < b` there is a nonzero polynomial
`g_S ∈ F_q[X₁, …, X_u]^{∏ᵢ [0, ℓᵢ − kᵢ]}_S`, i.e. with each `Xᵢ`-degree `≤ ℓᵢ − kᵢ`, vanishing at
every point of `S`.
(2) Let `g_S` be such a polynomial for every `S ⊆ E` with `|S| < b`. If `g_S(a) ≠ 0` for every
such `S` and every point `a ∈ A`, then `C` has X-distance `d_X ≥ b`. -/
theorem lemma_4_5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
      ∃ g ∈ polySpaceVanishing F
          (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
          (D.point '' (S : Set (∀ i, D.E i))), g ≠ 0) ∧
    ∀ g : Finset (∀ i, D.E i) → MvPolynomial (Fin u) F,
      (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        g S ∈ polySpaceVanishing F
            (Set.univ.pi fun i => Set.Icc (0 : ℝ) ((D.ℓ i : ℝ) - (D.A i).card))
            (D.point '' (S : Set (∀ i, D.E i))) ∧ g S ≠ 0) →
      (∀ S : Finset (∀ i, D.E i), S.card < ∏ i, (D.ℓ i - (D.A i).card + 1) →
        ∀ a ∈ D.setA, MvPolynomial.eval a (g S) ≠ 0) →
      ((∏ i, (D.ℓ i - (D.A i).card + 1) : ℕ) : ℕ∞) ≤ D.code.xDistance := by sorry

end AdvFTQC.Codes
