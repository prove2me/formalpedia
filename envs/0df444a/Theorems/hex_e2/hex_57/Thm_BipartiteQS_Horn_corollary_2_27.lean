-- Prove2me | Theorems.hex_e2.hex_57.Thm_BipartiteQS_Horn_corollary_2_27
-- name    : BipartiteQS.Horn.corollary_2_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:25.3576+00:00
-- url     : https://prove2.me/theorems/e257ca39-7c2e-5e9d-8ccf-a5af08faa6f9
-- title:
--   Corollary 2.27 — $c^\lambda_{\mu\nu}\ne0$ gives Hermitian $A$, $B$ with $\operatorname{Spec}A=\mu$, $\operatorname{Spec}B=\nu$, $\operatorname{Spec}(A+B)=\lambda$ (Horn's problem)
-- statement:
--   Let $\mu,\nu,\lambda\in\mathbb Z^d$ be highest weights of $U(d)$ (nonincreasing integer vectors; negative entries are allowed, as on p. 69 of the source), and suppose that for some $R,S\in\mathbb Z$ the shifted vectors $\mu+R\tau$, $\nu+S\tau$, $\lambda+(R+S)\tau$, with $\tau=(1,\dots,1)$, are Young frames $\mu'\vdash(k_1,d)$, $\nu'\vdash(k_2,d)$, $\lambda'\vdash(k_1+k_2,d)$ with Littlewood–Richardson coefficient $c^{\lambda'}_{\mu'\nu'}\ne0$. By (2.71) this is the condition $c^\lambda_{\mu\nu}\ne0$. For ordinary Young frames $\mu,\nu,\lambda$ with at most $d$ rows, take $R=S=0$. Then there exist Hermitian operators $A$ and $B$ on $\mathbb C^d$ such that
--   $$\operatorname{Spec}A=\mu,\qquad\operatorname{Spec}B=\nu,\qquad\operatorname{Spec}(A+B)=\lambda,$$
--   where $\operatorname{Spec}$ lists the eigenvalues with multiplicity in nonincreasing order.
--
--   Differences from the source:
--   - reading: c^λ_{µν} ≠ 0 for Young frames µ, ν, λ on which no positivity constraint µ_d, ν_d, λ_d ≥ 0 is imposed, the coefficient of such frames being given by the shift (µ + Rτ, ν + Sτ, λ + (R+S)τ), τ = (1, …, 1), under which it is invariant ((2.71)–(2.72), p. 69) → integer vectors µ, ν, λ ∈ ℤ^d and shifts R, S ∈ ℤ such that µ + Rτ, ν + Sτ, λ + (R+S)τ are the row vectors of Young frames µ' ⊢ (k₁, d), ν' ⊢ (k₂, d), λ' ⊢ (k₁+k₂, d) with c^{λ'}_{µ'ν'} ≠ 0; reason: the source extends the corollary to frames with negative entries and defines their coefficient through the shift (2.71); for ordinary frames R = S = 0 gives exactly the statement for polynomial frames, so the Lean covers the whole domain the page allows
--   - encoding: c^λ_{µν} (multiplicity, (2.10)–(2.11)), frames with at most d rows, spectra in ℝ^d → lrCoeff (dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν)) on published Partition d k, row lengths YoungDiagram.rowLen zero-padded to d entries; reason: Schur's lemma identifies the multiplicity with the hom dimension; the Hermitian operators act on ℂ^d, so the frames have at most d rows; same instances
--   - encoding: Hermitian operators A, B with Spec A = µ, Spec B = ν, Spec A + B = λ → IsHermSpectrumOf A µ ∧ IsHermSpectrumOf B ν ∧ IsHermSpectrumOf (A + B) λ, where IsHermSpectrumOf X r means r nonincreasing and X = U diag(r) U† for a unitary U; reason: a matrix of this form is Hermitian with eigenvalues r counted with multiplicity, and every Hermitian matrix has this form for its sorted spectrum; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.27, p. 70

import Mathlib
import Definitions.hex_e1.hex_74.Def_BipartiteQS_Horn_Basic

set_option autoImplicit false

namespace BipartiteQS.Horn

open QAlgorithms QAlgorithms.Schur

/-- Corollary 2.27, p. 70, for the Young frames with possibly negative entries that the thesis
allows (pp. 69–70, (2.70)–(2.72)): let `µ, ν, λ ∈ ℤ^d` be highest weights such that, for some
shifts `R, S ∈ ℤ` (`τ = (1, …, 1)`), `µ + Rτ`, `ν + Sτ`, `λ + (R + S)τ` are the row vectors of
Young frames `µ' ⊢ (k₁, d)`, `ν' ⊢ (k₂, d)`, `λ' ⊢ (k₁ + k₂, d)` with `c^{λ'}_{µ'ν'} ≠ 0`
(by (2.71) this is `c^λ_{µν} ≠ 0`; for ordinary frames take `R = S = 0`). Then there are
Hermitian operators `A`, `B` on `ℂ^d` with `Spec A = µ`, `Spec B = ν`, `Spec (A + B) = λ`. -/
theorem corollary_2_27 {d k₁ k₂ : ℕ} (mu nu la : Fin d → ℤ) (R S : ℤ)
    (mu' : Partition d k₁) (nu' : Partition d k₂) (la' : Partition d (k₁ + k₂))
    (hmu : ∀ i : Fin d, ((mu'.val.rowLen i : ℕ) : ℤ) = mu i + R)
    (hnu : ∀ i : Fin d, ((nu'.val.rowLen i : ℕ) : ℤ) = nu i + S)
    (hla : ∀ i : Fin d, ((la'.val.rowLen i : ℕ) : ℤ) = la i + (R + S))
    (hc : lrCoeff mu' nu' la' ≠ 0) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ,
      IsHermSpectrumOf A (fun i => (mu i : ℝ)) ∧
      IsHermSpectrumOf B (fun i => (nu i : ℝ)) ∧
      IsHermSpectrumOf (A + B) (fun i => (la i : ℝ)) := by sorry

end BipartiteQS.Horn
