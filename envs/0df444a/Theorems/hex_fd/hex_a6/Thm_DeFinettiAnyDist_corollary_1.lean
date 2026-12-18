-- Prove2me | Theorems.hex_fd.hex_a6.Thm_DeFinettiAnyDist_corollary_1
-- name    : DeFinettiAnyDist.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:58.923139+00:00
-- url     : https://prove2.me/theorems/fda6ba81-039b-56d0-ba55-9f53beff2c38
-- title:
--   Corollary 1 — standard pure-state de Finetti $(1-Dk/n)\Psi^{(k)}\le\int|\phi\rangle\langle\phi|^{\otimes k}d\mu_n$ with the explicit measure
-- statement:
--   **Corollary 1 (Standard de Finetti representation for states).** Fix integers $0\le k\le n$ and let $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(\mathcal H)$ be a symmetric pure state, $\dim\mathcal H=D\ge1$. Then there exists a probability measure $\mu_n$ on the set of pure states in $\mathcal H$ such that
--   $$\Big(1-\frac{Dk}n\Big)\Psi^{(k)}\le\int|\phi\rangle\langle\phi|^{\otimes k}d\mu_n(\phi).\qquad(51)$$
--   More explicitly, the probability measure can be chosen as $d\mu_n(\phi)=d_n\langle\phi|^{\otimes n}\Psi^{(n)}|\phi\rangle^{\otimes n}d\phi$ (52), with $d\phi$ the normalized Haar measure on pure states.
--
--   The statement asserts that (52) is a probability measure on pure states and that (51) holds for it.
--
--   Differences from the source:
--   - encoding: ℋ a finite-dimensional Hilbert space → ℋ = α → ℂ for a nonempty finite index type α (D = card α ≥ 1); reason: standing assumption of Section 3 (p. 10); a Hilbert space carrying states is nonzero
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: a probability measure on the set of pure states of ℋ → a probability measure on ℂ^D concentrated on unit vectors (`IsPureStateMeasure`); reason: a pure state is represented by a unit vector; every integrand depends only on |φ⟩⟨φ|
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: operator-valued integrals ∫ X dμ (Bochner) → entrywise integrals `matInt` together with entrywise integrability `MatIntegrable` in the conclusion; reason: in a finite-dimensional matrix space the Bochner integral is computed entrywise; asserting integrability excludes the junk value 0 of a non-integrable integral
--   - encoding: Dk/n at n = 0 → real division with x/0 = 0; reason: n = 0 forces k = 0, where the coefficient is 1 in both readings
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Corollary 1, p. 17

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Corollary 1** (Standard de Finetti representation for states; arXiv:2609.40343v1,
Corollary 1, p. 17). Fix integers `0 ≤ k ≤ n` and let `|Ψ^{(n)}⟩ ∈ Sym^n(ℋ)` be a symmetric pure
state, `dim ℋ = D ≥ 1`. The measure `dμ_n(φ) = d_n ⟨φ|^{⊗n} Ψ^{(n)} |φ⟩^{⊗n} dφ` (52), with `dφ`
the normalized unitarily invariant measure on pure states, is a probability measure on pure states,
and `(1 - Dk/n) Ψ^{(k)} ≤ ∫ |φ⟩⟨φ|^{⊗k} dμ_n(φ)` (51). -/
theorem corollary_1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k : ℕ) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ) (hsym : IsSymVec Ψ)
    (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    IsPureStateMeasure (corMeasure μφ n (proj Ψ)) ∧
      MatIntegrable (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) ∧
      (matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) -
        ((1 - (Fintype.card α : ℝ) * k / n : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef := by sorry

end DeFinettiAnyDist
