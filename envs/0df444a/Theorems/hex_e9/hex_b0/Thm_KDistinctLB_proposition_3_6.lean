-- Prove2me | Theorems.hex_e9.hex_b0.Thm_KDistinctLB_proposition_3_6
-- name    : KDistinctLB.proposition_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:11.648437+00:00
-- url     : https://prove2.me/theorems/e9b0aa26-2fb4-5bd1-86b7-bcb89086e2cb
-- title:
--   Proposition 3.6 — $\Upsilon\psi_t$ and $\Upsilon_\mu\psi_t$ are the algorithm's states on non-uniform initial states (Eqs. (3.28)–(3.29))
-- statement:
--   For a hidden computational problem, a type $\mu$ and every $t$: $\Upsilon\psi_t$ and $\Upsilon_\mu\psi_t$ are the states of the algorithm (3.11) after the $t$-th query, run on $\mathcal Y\otimes\mathcal A$ from the initial states
--   $$\sum_{(\mu,y)\in Y}\sqrt{p_{\mu,y}}\,|\mu,y\rangle|0\rangle_{\mathcal A}\quad\text{and}\quad\sum_{y\in Y_\mu}\sqrt{p'_{\mu,y}}\,|\mu,y\rangle|0\rangle_{\mathcal A},$$
--   and $\Upsilon\psi'_t,\Upsilon_\mu\psi'_t$ are the states before the $(t+1)$-st query. Explicitly,
--   $$\Upsilon\psi_t=\sum_{(\mu,y)}\sqrt{p_{\mu,y}}|\mu,y\rangle|\psi_{y,t}\rangle,\qquad \Upsilon_\mu\psi_t=\sum_{y\in Y_\mu}\sqrt{p'_{\mu,y}}|\mu,y\rangle|\psi_{y,t}\rangle,$$
--   and the same with $\psi'_t$, $\psi'_{y,t}$.
--
--   **Formalization Note** The phrase "whenever $\psi_t$ is defined" is automatic: the uniform states are defined for every $t$.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 16, Proposition 3.6

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Proposition 3.6** with Eqs. (3.28)–(3.29) (arXiv:2604.05133v2, p. 16). `Υψ_t` and
`Υ_μψ_t` are the states of the algorithm (3.11) after the `t`-th query on the initial states
`Σ_{(μ,y)∈Y} √p_{μ,y}|μ,y⟩|0⟩_A` and `Σ_{y∈Y_μ} √p'_{μ,y}|μ,y⟩|0⟩_A`, and `Υψ'_t`, `Υ_μψ'_t`
are the states before the `(t+1)`-st query; explicitly
`Υψ_t = Σ √p_{μ,y}|μ,y⟩|ψ_{y,t}⟩`, `Υ_μψ_t = Σ_{y∈Y_μ} √p'_{μ,y}|μ,y⟩|ψ_{y,t}⟩`, and likewise
with `ψ'`. -/
theorem proposition_3_6 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (A : QueryAlg n q W R) (μ : M) (t : ℕ) :
    app (liftA P.Ups) (A.psi t) = P.runY A (P.initY A) t ∧
    app (liftA (P.UpsT μ)) (A.psi t) = P.runY A (P.initYT A μ) t ∧
    app (liftA P.Ups) (A.psi' t) = P.runY' A (P.initY A) t ∧
    app (liftA (P.UpsT μ)) (A.psi' t) = P.runY' A (P.initYT A μ) t ∧
    app (liftA P.Ups) (A.psi t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      ((Real.sqrt (P.prob p.1) : ℝ) : ℂ) * A.st (P.str p.1) t p.2) ∧
    app (liftA (P.UpsT μ)) (A.psi t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      if P.typ p.1 = μ then
        ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) * A.st (P.str p.1) t p.2 else 0) ∧
    app (liftA P.Ups) (A.psi' t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      ((Real.sqrt (P.prob p.1) : ℝ) : ℂ) * A.st' (P.str p.1) t p.2) ∧
    app (liftA (P.UpsT μ)) (A.psi' t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      if P.typ p.1 = μ then
        ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) * A.st' (P.str p.1) t p.2 else 0) := by sorry

end KDistinctLB
