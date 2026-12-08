-- Prove2me | Theorems.hex_fa.hex_67.Thm_EmbSelfTest_corollary_4_6
-- name    : EmbSelfTest.corollary_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:53:35.930312+00:00
-- url     : https://prove2.me/theorems/fa67c1e3-b0bf-5abd-b970-5387ee1a1841
-- title:
--   Corollary 4.6 — every optimal cyclic model of G_emb yields an exact embezzlement protocol for Φ_2, unique up to unitary equivalence
-- statement:
--   There are fixed noncommutative polynomials $P^A,R_0,R_1$ in Alice's and $P^B,T_0,T_1$ in Bob's measurement operators such that for every optimal cyclic commuting operator model $(H,M,N,\psi)$ of $G_{emb}$, with $E=P^A(M)P^B(N)$, $K=EH$ and $\xi=\sqrt3\,E\psi$:
--   - $E$ is an orthogonal projection and $\|\xi\|=1$;
--   - $R_i(M)$ and $T_j(N)$ commute with $E$, so $r_i=R_i(M)|_K$ and $t_j=T_j(N)|_K$ act on $K$;
--   - $\sum_ir_i^*r_i\le1_K$, $\sum_jt_j^*t_j\le1_K$ and $\langle\xi,r_it_j\xi\rangle=\delta_{ij}/\sqrt2$,
--
--   so the vector state of $\xi$ on $C^*(r_0,r_1)\otimes_{\max}C^*(t_0,t_1)$ with $(r_0,r_1)$, $(t_0,t_1)$ is an exact embezzlement protocol for $|\Phi_2\rangle=(|00\rangle+|11\rangle)/\sqrt2$ in the sense of Definition 2.10 ($\alpha_0=\alpha_1=1/\sqrt2$). Moreover, for any two optimal cyclic models there is a unitary $W:K\to K'$ with $W\xi=\xi'$, $Wr_i=r'_iW$ and $Wt_j=t'_jW$ (the extracted catalyst and local operators are unique up to unitary equivalence).
--
--   Differences from the source:
--   - reading: 'Every optimal cyclic model for G_emb determines an exact embezzlement protocol … The extracted catalyst and local operators are unique up to unitary equivalence' → fixed polynomials P^A, R_i (Alice), P^B, T_j (Bob), independent of the model, such that every optimal cyclic model gives the protocol above; any two optimal cyclic models give unitarily equivalent (ξ, r, t); reason: the proof (pp. 22–23) extracts E, ξ, r_i = (V^A_{i+1})^*|_K, t_j = (V^B_{j+1})^*|_K through matrix units that are "fixed polynomials in the measurement operators"
--   - encoding: K = E H, operators restricted to K, a unitary W : K → K' → operators on H commuting with E; a partial isometry W : H → H' with W^*W = E, WW^* = E', W R_i(M) E = R_i(M') W, W T_j(N) E = T_j(N') W; Σ r_i^* r_i ≤ 1_K as E(Σ R_i^* R_i)E ≤ E (Loewner order); reason: equivalent formulations on H; avoids subspace types
--   - encoding: Definition 2.10 for A = C*(r_0, r_1), B = C*(t_0, t_1) and the state ω(a ⊗ b) = ⟨ξ| ab |ξ⟩ → the conditions Σ r_i^* r_i ≤ 1_K, Σ t_j^* t_j ≤ 1_K and ⟨ξ, r_i t_j ξ⟩ = δ_ij/√2; reason: C*(r) and C*(t) commute (R_i(M), T_j(N) are polynomials in the commuting self-adjoint families M, N and commute with E), so the vector state of ξ is a state on C*(r) ⊗max C*(t)
--   - encoding: polynomials in the measurement operators → FreeAlgebra ℂ (X × A) evaluated at M (aliceEval), FreeAlgebra ℂ (Y × B) at N (bobEval); reason: the effects are self-adjoint, so stars are not needed
--   - encoding: ω_qc(G) = supremum of the expected score over commuting operator strategies; optimal = attaining ω_qc → qcValue G = sSup of score G S.corr over models S in universe u; S.IsOptimal G :⇔ score G S.corr = qcValue G; reason: same supremum; the set is nonempty and bounded for the games used
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Corollary 4.6, p. 22

import Mathlib
import Definitions.hex_a8.hex_51.Def_EmbSelfTest_MatrixUnits
import Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame

namespace EmbSelfTest

open scoped InnerProductSpace

universe u

/-- Corollary 4.6 (arXiv:2609.38083v2, p. 22). Every optimal cyclic model for `G_emb` determines
an exact embezzlement protocol for `|Φ_2⟩ = (|00⟩ + |11⟩)/√2`, and the extracted catalyst and
local operators are unique up to unitary equivalence. Precisely: there are fixed noncommutative
polynomials `P^A, R_0, R_1` in Alice's and `P^B, T_0, T_1` in Bob's measurement operators such
that, for every optimal cyclic model, `E = P^A(M) P^B(N)` is an orthogonal projection onto
`K = E H`, `ξ = √3 E ψ` is a unit vector, `r_i = R_i(M)|_K` and `t_j = T_j(N)|_K` act on `K`
(they commute with `E`), `Σ r_i^* r_i ≤ 1_K`, `Σ t_j^* t_j ≤ 1_K` and
`⟨ξ| r_i t_j |ξ⟩ = δ_ij/√2` (Definition 2.10 for `α = (1/√2, 1/√2)` with the vector state of
`ξ` on `C*(r_0, r_1) ⊗_max C*(t_0, t_1)`); and for any two optimal cyclic models there is a
unitary `W : K → K'` with `W ξ = ξ'`, `W r_i = r'_i W`, `W t_j = t'_j W`. -/
theorem corollary_4_6 :
    ∃ (PA PB : FreeAlgebra ℂ (EQ × Ans)) (R T : Fin 2 → FreeAlgebra ℂ (EQ × Ans)),
      (∀ S : COModel.{u} EQ EQ Ans Ans, S.IsOptimal embGame → S.IsCyclic →
        IsStarProjection (S.aliceEval PA * S.bobEval PB) ∧
        ‖(Real.sqrt 3 : ℂ) • (S.aliceEval PA * S.bobEval PB) S.ψ‖ = 1 ∧
        (∀ i, Commute (S.aliceEval PA * S.bobEval PB) (S.aliceEval (R i))) ∧
        (∀ j, Commute (S.aliceEval PA * S.bobEval PB) (S.bobEval (T j))) ∧
        (S.aliceEval PA * S.bobEval PB) *
            (∑ i, star (S.aliceEval (R i)) * S.aliceEval (R i)) *
            (S.aliceEval PA * S.bobEval PB) ≤ S.aliceEval PA * S.bobEval PB ∧
        (S.aliceEval PA * S.bobEval PB) *
            (∑ j, star (S.bobEval (T j)) * S.bobEval (T j)) *
            (S.aliceEval PA * S.bobEval PB) ≤ S.aliceEval PA * S.bobEval PB ∧
        ∀ i j, ⟪(Real.sqrt 3 : ℂ) • (S.aliceEval PA * S.bobEval PB) S.ψ,
            (S.aliceEval (R i) * S.bobEval (T j))
              ((Real.sqrt 3 : ℂ) • (S.aliceEval PA * S.bobEval PB) S.ψ)⟫_ℂ =
          if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) ∧
      (∀ S S' : COModel.{u} EQ EQ Ans Ans, S.IsOptimal embGame → S.IsCyclic →
        S'.IsOptimal embGame → S'.IsCyclic →
        ∃ W : S.H →L[ℂ] S'.H,
          (ContinuousLinearMap.adjoint W).comp W = S.aliceEval PA * S.bobEval PB ∧
          W.comp (ContinuousLinearMap.adjoint W) = S'.aliceEval PA * S'.bobEval PB ∧
          W ((Real.sqrt 3 : ℂ) • (S.aliceEval PA * S.bobEval PB) S.ψ) =
            (Real.sqrt 3 : ℂ) • (S'.aliceEval PA * S'.bobEval PB) S'.ψ ∧
          (∀ i, W.comp (S.aliceEval (R i) * (S.aliceEval PA * S.bobEval PB)) =
            (S'.aliceEval (R i)).comp W) ∧
          ∀ j, W.comp (S.bobEval (T j) * (S.aliceEval PA * S.bobEval PB)) =
            (S'.bobEval (T j)).comp W) := by sorry

end EmbSelfTest
