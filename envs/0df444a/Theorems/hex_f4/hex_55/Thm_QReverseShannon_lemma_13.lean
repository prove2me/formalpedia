-- Prove2me | Theorems.hex_f4.hex_55.Thm_QReverseShannon_lemma_13
-- name    : QReverseShannon.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:54.20727+00:00
-- url     : https://prove2.me/theorems/f455d892-4789-5376-8da7-82f3a2c898ec
-- title:
--   Lemma 13 — joint typicality in the Schur basis
-- statement:
--   There is an absolute constant $c>0$ such that the following holds. Let $A,B,E$ be finite systems with $d=\max(d_A,d_B,d_E)\ge2$, let $U_{\mathcal N}:A\to B\otimes E$ be an isometry, and let $\delta>0$ and $n\in\mathbb N$. Let $|\phi\rangle^{R^nA^n}$ be a unit vector and $|\Psi\rangle=(I\otimes U_{\mathcal N})^{\otimes n}|\phi\rangle$. Then
--   $$\Big\|\,|\Psi\rangle-\sum_{(\lambda_A,\lambda_B,\lambda_E)\in\mathcal T^n_{\mathcal N,\delta}}I\otimes\big((\Pi_{\lambda_B}\otimes\Pi_{\lambda_E})U_{\mathcal N}^{\otimes n}\Pi_{\lambda_A}\big)|\phi\rangle\Big\|^2\le(n+d)^{c\,d^2}\,2^{-n\delta^2/(8\log_2^2d)}.$$
--
--   Differences from the source:
--   - reading: ‖ |v⟩ ‖₁ of a vector (appendix (109)) → ‖ |v⟩⟨v| ‖₁ = ‖v‖² (squared Euclidean norm); reason: the proof's (110)-(111) equate the norm with Tr(…), the trace norm of the projector
--   - reading: n^{O(d²)} → ∃ absolute c > 0 with (n + d)^{c d²}; reason: the proof's bound (n+d)^{d(3d+5)/2} is of this form; (n+d) instead of n keeps n = 0, 1 meaningful
--   - encoding: exp → base 2; reason: Sec. I-B: log and exp are base 2
--   - encoding: d = max(d_A, d_B, d_E) → 2 ≤ d; reason: at d = 1, δ/log d in (82) and δ²/(8 log² d) are undefined
--   - reading: the main-text (83) for |ϕ⟩^{⊗n} and the appendix (109) for |ϕ⟩^{R^nA^n} → (109) for every unit vector ϕ on R ⊗ A^{⊗n}, R any finite reference; reason: (109) is the paper's restated lemma and contains (83) as the case ϕ = φ^{⊗n}
--   - encoding: Π_λ on (ℂ^d)^{⊗n} with each system embedded in ℂ^d → Π_λ defined on X^{⊗n} for X = A, B, E (λ ∈ I_{d,n}); reason: the projector is a combination of permutation operators, so it commutes with the embedding and restricts to the same operator
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Lemma 13, p. 24 (appendix restatement (109), pp. 33-34)

import Definitions.hex_fd.hex_c2.Def_QReverseShannon_SchurWeyl

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Lemma 13 ([41]), p. 24, restated and
proved in the appendix, p. 33-34: "Let `d = max(d_A, d_B, d_E)`. For any state `|ϕ⟩^{R^nA^n}` with
`|Ψ⟩ = (I ⊗ U_N)^{⊗n}|ϕ⟩`,
`‖ |Ψ⟩ − ∑_{(λ_A,λ_B,λ_E) ∈ T^n_{N,δ}} I ⊗ ((Π_{λ_B} ⊗ Π_{λ_E}) U_N^{⊗n} Π_{λ_A})|ϕ⟩ ‖₁ ≤
n^{O(d²)} exp(−n δ²/(8 log²(d)))` (109)." (The main-text (83) is the case `ϕ = φ^{⊗n}`.)
-/

open Matrix
open scoped Kronecker

namespace QReverseShannon

/-- **Lemma 13 (joint typicality in the Schur basis).** There is an absolute constant `c > 0` such
that for all finite `A`, `B`, `E` with `d = max(|A|, |B|, |E|) ≥ 2`, every isometry `U_N : A → B ⊗ E`,
`δ > 0`, `n`, finite reference `R` and unit vector `ϕ` on `R ⊗ A^{⊗n}`, the vector
`v = Ψ − ∑_{T^n_{N,δ}} (I ⊗ (Π_{λ_B} ⊗ Π_{λ_E}) U_N^{⊗n} Π_{λ_A}) ϕ` satisfies
`‖ |v⟩⟨v| ‖₁ = ‖v‖² ≤ (n + d)^{c d²} · 2^{−n δ² / (8 (log₂ d)²)}`. -/
theorem lemma_13 :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ), IsIsometry U →
      2 ≤ max (Fintype.card A) (max (Fintype.card B) (Fintype.card E)) →
      ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
        (ϕ : R × (Fin n → A) → ℂ), IsUnitVec ϕ →
        let d := max (Fintype.card A) (max (Fintype.card B) (Fintype.card E))
        ∑ p : R × ((Fin n → B) × (Fin n → E)),
            ‖(∑ a, isoPow U n p.2 a * ϕ (p.1, a)) -
              ∑ t ∈ typFinset d n δ U,
                ∑ a, ((schurProj (X := B) t.2.1 ⊗ₖ schurProj (X := E) t.2.2) * isoPow U n *
                  schurProj (X := A) t.1) p.2 a * ϕ (p.1, a)‖ ^ 2 ≤
          ((n : ℝ) + d) ^ (c * (d : ℝ) ^ 2) *
            (2 : ℝ) ^ (-((n : ℝ) * δ ^ 2) / (8 * (Real.logb 2 d) ^ 2)) := by sorry

end QReverseShannon
