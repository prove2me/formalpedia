-- Prove2me | Theorems.hex_f0.hex_c7.Thm_IndistCorr_lemma_5_1_prime
-- name    : IndistCorr.lemma_5_1_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:15.424861+00:00
-- url     : https://prove2.me/theorems/f0c71d06-1565-5d08-a64d-644907468e38
-- title:
--   Lemma 5.1' (corrected: witness clause needs $\delta\in Sl_k$): $W=P-\frac\varepsilon cC$ is $\ge0$ on $Sl_{k-1}$ and detects the edge state $\delta$
-- statement:
--   Let $k\ge2$ and let $\delta$ be a bosonic $k$-edge state. Let $C$ be a positive operator on $S(\mathbb C^K\otimes\mathbb C^K)$ with $\operatorname{Tr}(\delta C)>0$, $P$ a positive operator with $R(P)=K(\delta)$, $\varepsilon=\inf_{|\psi_{<k}\rangle}\langle\psi_{<k}|P|\psi_{<k}\rangle$ and $c=\sup_{|\psi\rangle}\langle\psi|C|\psi\rangle$ (normalized vectors), and
--   $$W=P-\frac\varepsilon c\,C.\qquad(86)$$
--   Then $W$ is a hermitian operator on $S(\mathbb C^K\otimes\mathbb C^K)$ with $\operatorname{Tr}(W\sigma)\ge0$ for every $\sigma\in Sl_{k-1}$, $W$ detects $\delta$ ($\operatorname{Tr}(W\delta)<0$), and if $\delta\in Sl_k$ (Slater number exactly $k$) then $W$ is a bosonic $k$-Slater witness.
--
--   Differences from the source:
--   - correction: W is a bosonic k-SlW for every bosonic k-edge state δ → for every k-edge δ: W hermitian on S, Tr(Wσ) ≥ 0 on Sl_{k−1}, Tr(Wδ) < 0; and W is a k-SlW when δ ∈ Sl_k (Slater number exactly k); reason: the second clause of Definition 5.3' (some ρ ∈ Sl_k with Tr(Wρ) < 0) can fail when δ has Slater number > k: K = 3, k = 2, δ = |ψ⟩⟨ψ|, ψ = Σₐ|aa⟩/√3, P = 1_s − |ψ⟩⟨ψ|, C = |χ⟩⟨χ| with χ = ψ/10 + √0.99 (|00⟩ − |11⟩)/√2 gives ε = 2/3, c = 1 and ⟨φ|W|φ⟩ ≥ 0.06 on every normalized φ of Slater rank ≤ 2 (numerical check, DISPROOF.md); with δ ∈ Sl_k, Tr(Wδ) < 0 supplies the clause; only that clause is made conditional, the other clauses of the printed conclusion are kept for every edge state. The edge states produced by (85) from a state of Slater number k are in Sl_k (the printed form: lemma_5_1_prime_printed_false)
--   - encoding: ε and c "over |ψ<k⟩" and "over |ψ⟩" → real sInf over normalized symmetric vectors of Slater rank < k; real sSup over normalized symmetric vectors; reason: nonempty compact sets for K ≥ 1 and k ≥ 2
--   - encoding: k-SlW of Definition 5.3' → IsWitnessB K k, which includes k ≥ 2; the lemma assumes k ≥ 2; reason: Definition 5.3' defines witnesses only for k ≥ 2
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 5.1', p. 32 (PDF 32), with the definitions before Lemma 5.1 (p. 28)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 5.1'** (arXiv:quant-ph/0203060v1, p. 32; corrected: the class-`k` witness clause needs
`δ ∈ Sl_k`). Let `δ` be a bosonic `k`-edge state (`k ≥ 2`), `C` a positive operator on
`S(ℂ^K⊗ℂ^K)` with `Tr(δC) > 0`, `P` a positive operator with `R(P) = K(δ)`,
`ε = inf_{|ψ_{<k}⟩} ⟨ψ_{<k}|P|ψ_{<k}⟩` and `c = sup_ψ ⟨ψ|C|ψ⟩` (normalized vectors), and
`W = P − (ε/c) C` (86). Then `W` is a hermitian operator on `S(ℂ^K⊗ℂ^K)` with `Tr(Wσ) ≥ 0` for every
`σ ∈ Sl_{k−1}`, `W` detects `δ`, and, if `δ ∈ Sl_k` (Slater number exactly `k`), `W` is a bosonic
`k`-Slater witness. (Printed: `W` is a `k`-Slater witness for every `k`-edge state `δ`; false when
`δ` has Slater number `> k`, see `lemma_5_1_prime_printed_false`.) -/
theorem lemma_5_1_prime (K k : ℕ) (hk : 2 ≤ k) (δ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (hδ : IsEdgeB K k δ)
    (C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (hC : C.PosSemidef) (hCs : IsSymOp C)
    (hδC : 0 < (δ * C).trace.re)
    (P : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (hP : P.PosSemidef) (hPs : IsSymOp P)
    (hPR : rangeOp P = kerSym δ) :
    let ε := sInf {x : ℝ | ∃ ψ, IsLtVecB K k ψ ∧ x = expect P ψ}
    let c := sSup {x : ℝ | ∃ ψ, IsSymVec ψ ∧ IsUnitVec ψ ∧ x = expect C ψ}
    let W := P - ((ε / c : ℝ) : ℂ) • C
    W.IsHermitian ∧ IsSymOp W ∧ (∀ σ ∈ SlB K (k - 1), 0 ≤ (W * σ).trace.re) ∧ DetectsB W δ ∧
      (δ ∈ SlB K k → IsWitnessB K k W) := by sorry

end IndistCorr
