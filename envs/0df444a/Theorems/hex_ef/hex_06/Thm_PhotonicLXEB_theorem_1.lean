-- Prove2me | Theorems.hex_ef.hex_06.Thm_PhotonicLXEB_theorem_1
-- name    : PhotonicLXEB.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:43.056644+00:00
-- url     : https://prove2.me/theorems/ef0622f0-942e-59dc-a50b-b3fe3eea6279
-- title:
--   Theorem 1: anticoncentration in saturated Boson Sampling, $\mathrm{AC}(m,n)\le8m/n+9$
-- statement:
--   Let $|\mathbf n_0\rangle\langle\mathbf n_0|$ be the collision-free Fock state of $n$ photons in $m$ modes ($1\le n\le m$), $p_U(\mathbf n)=p_{|\mathbf n_0\rangle\langle\mathbf n_0|,U}(\mathbf n)$ and $\mathrm{AC}(m,n)=|\mathcal S_{m,n}|\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf n_0\rangle\langle\mathbf n_0|)$. Then
--
--   (73) $\mathrm{AC}(m,n)\le 8m/n+9$;
--
--   (74) for every $\tau\in[0,1]$, $\displaystyle\Pr_{U\sim\mathrm{Haar}(m),\,\mathbf n\sim\mathcal U_{m,n}}\Big[p_U(\mathbf n)\ge\frac\tau{|\mathcal S_{m,n}|}\Big]\ge\frac{(1-\tau)^2}{8m/n+9}$;
--
--   and in the saturated regime $m=\Theta(n)$ — every sequence $(m_n)$ with $n\le m_n\le c\,n$ for all $n\ge1$ — the collision-free inputs $|\mathbf n_0\rangle\langle\mathbf n_0|\in D(\mathrm{Sym}^n(\mathbb C^{m_n}))$ satisfy average anticoncentration in the sense of Definition 1 (one constant $C>0$ for all $n\ge1$, $\tau\in[0,1]$).
--
--   Differences from the source:
--   - reading: "a collision-free Fock state supporting n photons in m modes", "every n ≥ 1" → 1 ≤ n ≤ m; reason: n ≤ m is the existence domain of |n₀⟩ (Eq. (8)); m = n = 1 is included
--   - reading: m = Θ(n) → n ≤ m_n ≤ c·n for all n ≥ 1, for an arbitrary real c; reason: n ≤ m_n is forced by the collision-free input; an upper bound holding only eventually can be made to hold for all n ≥ 1 by enlarging c
--   - reading: "satisfies average anticoncentration according to Definition 1" (and "bounded away from zero uniformly in n") → IsAvgAnticonc for the sequence n ↦ |n₀⟩⟨n₀| ∈ D(Sym^n(ℂ^{m_n})); reason: footnote 5 (p. 17): Definition 1 is a property of a sequence of states with one universal constant C
--   - encoding: Pr over independent U ∼ Haar(m), n ∼ U_{m,n} → |S_{m,n}|⁻¹ Σ_n Haar{U : …} (prJoint); reason: Eq. (70)
-- source:
--   arXiv:2604.15258v2, Theorem 1, p. 18

import Mathlib
import Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC
import Definitions.hex_73.hex_0c.Def_PhotonicLXEB_IsAvgAnticonc

namespace PhotonicLXEB

/-- **Theorem 1** (Anticoncentration in saturated Boson Sampling), Kolarovszki, Kaposi, Zimborás,
Oszmaniec, arXiv:2604.15258v2, Theorem 1, Eqs. (73)–(74), p. 18. Let `|n₀⟩⟨n₀|` be the collision-free
Fock state of `n` photons in `m` modes (`1 ≤ n ≤ m`, Eq. (8)), `p_U(n) = p_{|n₀⟩⟨n₀|,U}(n)` and
`AC(m, n) = AC^{(n)}_{|n₀⟩⟨n₀|} = |S_{m,n}| LXE^{(n)}_ref(|n₀⟩⟨n₀|)`. Then
(73) `AC(m, n) ≤ 8m/n + 9`;
(74) for every `τ ∈ [0, 1]`, `Pr_{U∼Haar(m), n∼U_{m,n}}[p_U(n) ≥ τ/|S_{m,n}|] ≥ (1 − τ)²/(8m/n + 9)`;
and, in the saturated regime `m = Θ(n)` (`n ≤ m_n ≤ c·n` for all `n ≥ 1`), the sequence of
collision-free inputs satisfies average anticoncentration in the sense of Definition 1. -/
theorem theorem_1 :
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → AC m n ≤ 8 * (m : ℝ) / n + 9) ∧
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → ∀ τ : ℝ, τ ∈ Set.Icc (0 : ℝ) 1 →
      (1 - τ) ^ 2 / (8 * (m : ℝ) / n + 9) ≤
        prJoint m n
          {p | τ / ((occPatterns m n).card : ℝ) ≤
            outProb (n0proj m n) (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2}) ∧
    (∀ c : ℝ, ∀ mseq : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → n ≤ mseq n ∧ (mseq n : ℝ) ≤ c * n) →
      IsAvgAnticonc mseq fun n => n0proj (mseq n) n) := by sorry

end PhotonicLXEB
