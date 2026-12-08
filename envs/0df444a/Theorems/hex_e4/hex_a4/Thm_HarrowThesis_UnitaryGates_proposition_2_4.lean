-- Prove2me | Theorems.hex_e4.hex_a4.Thm_HarrowThesis_UnitaryGates_proposition_2_4
-- name    : HarrowThesis.UnitaryGates.proposition_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:11.931338+00:00
-- url     : https://prove2.me/theorems/e4a420c0-9293-546a-8fad-b8a90fe5ee6c
-- title:
--   Proposition 2.4 — $H(\lambda)\le E(U)\le\log\mathrm{Sch}(U)$ for the operator-Schmidt coefficients of a unitary
-- statement:
--   Let $U$ be a unitary on $\mathcal H_A\otimes\mathcal H_B$ ($d_A=\dim\mathcal H_A$, $d_B=\dim\mathcal H_B$) with Schmidt decomposition $U=\sum_{i=1}^m\sqrt{d_Ad_B\lambda_i}\,A_i\otimes B_i$, where $\lambda_i>0$ and $\operatorname{Tr}A_i^\dagger A_j=\operatorname{Tr}B_i^\dagger B_j=\delta_{ij}$ (so $\sum_i\lambda_i=1$). Then $H(\lambda)=\sum_i-\lambda_i\log\lambda_i\le E(U)\le H_0(\lambda)=\log\mathrm{Sch}(U)$, and $\mathrm{Sch}(U)=m$; $E(U)$ is the entanglement capacity of Eq. (2.6), logarithms base 2.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - generalization: U ∈ U_{d×d}, a gate on ℂ^d ⊗ ℂ^d ("the generalization to d_A × d_B is straightforward", p. 56) → a unitary on ℂ^A ⊗ ℂ^B for arbitrary finite nonempty A, B (d_A × d_B); reason: the book announces this generalization; A = B = Fin d gives the printed statement
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - reading: E(U) = "the largest E such that ⟨U⟩ ≥ E[qq]" (Eq. (2.6)) → supremum in EReal of {0} ∪ {E > 0 : ⟨U⟩ ≥ E[qq]}; reason: the maximum exists (the region is closed, p. 61) and equals the supremum; E = 0 (generate nothing) is always achievable and zα is defined for z > 0 only (Definition 1.20); EReal has no junk value on unbounded sets
--   - reading: "If U has Schmidt decomposition U = Σ_i √(d_A d_B λ_i) A_i ⊗ B_i" with the normalisation of Eq. (2.2) → Tr A_i†A_j = δ_ij and Tr B_i†B_j = δ_ij (Hilbert–Schmidt orthonormal factors) and λ_i > 0; reason: only with this normalisation is λ a probability vector for unitary U (Tr U†U = d_A d_B Σ_i λ_i), as H(λ) and H_0(λ) require; with Eq. (2.2)'s normalisation the prefactor √(d_A d_B) would make Σλ_i = 1/(d_A d_B). The λ_i are the same numbers as in Lemma 2.3 applied to U
--   - encoding: H_0(λ) = log Sch(U) → E(U) ≤ log₂ Sch(U) together with the clause Sch(U) = m; reason: H_0(λ) = log m is the Rényi-0 entropy of λ; the clause states m = Sch(U)
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.4, p. 57

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.4**, Harrow, arXiv:quant-ph/0512255v1, p. 57. If the bipartite unitary `U`
on `H_A ⊗ H_B` (`d_A = dim H_A`, `d_B = dim H_B`) has Schmidt decomposition
`U = Σ_{i=1}^m √(d_A d_B λ_i) A_i ⊗ B_i` (`λ_i > 0`, `Tr A_i†A_j = δ_ij`, `Tr B_i†B_j = δ_ij`, so
that `λ` is a probability vector), then
`H(λ) = Σ_i −λ_i log λ_i ≤ E(U) ≤ H₀(λ) = log Sch(U)`, where `Sch(U) = m`. -/
theorem proposition_2_4 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) {m : ℕ} (lam : Fin m → ℝ)
    (UA : Fin m → Matrix A A ℂ) (UB : Fin m → Matrix B B ℂ) (hlam : ∀ i, 0 < lam i)
    (hA : ∀ i j, ((UA i)ᴴ * UA j).trace = if i = j then 1 else 0)
    (hB : ∀ i j, ((UB i)ᴴ * UB j).trace = if i = j then 1 else 0)
    (hdec : U = ∑ i, ((Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B * lam i) : ℝ) : ℂ) •
      (UA i ⊗ₖ UB i)) :
    ((shannon lam : ℝ) : EReal) ≤ entCap U ∧
    entCap U ≤ ((Real.logb 2 (opSchmidtRank U) : ℝ) : EReal) ∧
    opSchmidtRank U = m := by sorry

end HarrowThesis.UnitaryGates
