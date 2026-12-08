-- Prove2me | Theorems.hex_ea.hex_ee.Thm_EisertEntQIT_ClassicalInfo_proposition_5_6
-- name    : EisertEntQIT.ClassicalInfo.proposition_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:10.174513+00:00
-- url     : https://prove2.me/theorems/eaee8fcf-1d3a-5af3-bd79-bc4ff879a0c8
-- title:
--   Proposition 5.6 (corrected: square-root amplitudes in (5.75); (5.70) normalized) — pure pairs, lost order: $D_\leftrightarrow$ for even n, $\Delta D_\leftrightarrow\le\Delta I$, equality for n = 2
-- statement:
--   Let Alice and Bob share $n$ pairs of qubits, each in the same pure state with unit vector $|\psi\rangle\in\mathbb C^2\otimes\mathbb C^2$, on $\mathcal H_A\otimes\mathcal H_B$, $\mathcal H_A=\mathcal H_B=(\mathbb C^2)^{\otimes n}$. Both parties lose all classical information about the order of their particles:
--   $$\sigma=\frac1{(n!)^2}\sum_{\pi_A,\pi_B\in S_n}(\pi_A\otimes\pi_B)|\psi\rangle\langle\psi|^{\otimes n}(\pi_A\otimes\pi_B)^\dagger\quad(5.70).$$
--   1. (Exact value, $n=2J$, $J=1,2,\dots$; (5.72)–(5.76).) Let $\alpha$ be a squared Schmidt coefficient of $|\psi\rangle$, $\beta=1-\alpha$ (equivalently $\det\operatorname{tr}_B|\psi\rangle\langle\psi|=\alpha\beta$, which forces $\alpha\in[0,1]$). For every angular-momentum basis $|j,m,\alpha_j\rangle$ of $(\mathbb C^2)^{\otimes2J}$ (as in Lemma 5.5) and every choice of labels $\alpha_j,\beta_j$,
--   $$D_\leftrightarrow(\sigma)=\sum_{j=0}^Jd_j^2p_j\,S\big(\operatorname{tr}_A[|\psi_j(\alpha_j,\beta_j)\rangle\langle\psi_j(\alpha_j,\beta_j)|]\big),\qquad p_j=\sum_{m=-j}^j\frac{\alpha^{J-m}\beta^{J+m}}{d_j},$$
--   where $|\psi_j(\alpha_j,\beta_j)\rangle$ is the normalization of $\sum_{m=-j}^j\alpha^{(j-m)/2}\beta^{(j+m)/2}|j,m,\alpha_j\rangle|j,m,\beta_j\rangle$.
--   2. For every $n=1,2,\dots$: $\Delta D_\leftrightarrow/\Delta I\le1$ (5.71), with $\Delta D_\leftrightarrow=D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes n})-D_\leftrightarrow(\sigma)$ and $\Delta I=S(\sigma)$; stated as $D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes n})\le D_\leftrightarrow(\sigma)+S(\sigma)$.
--   3. For $n=2$ equality holds: $D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes2})=D_\leftrightarrow(\sigma)+S(\sigma)$.
--
--   Differences from the source:
--   - correction: σ = ∑_{π_A,π_B∈S_n}(π_A⊗π_B)ρ(π_A⊗π_B) (printed without normalization and without the adjoint) → σ = (n!)^{-2} ∑_{π_A,π_B}(π_A⊗π_B)ρ(π_A⊗π_B)† (forgetOrder); reason: as printed σ has trace (n!)² and is not a state; the proof treats σ as a state (its weights d_j²p_j sum to ∑_j(2j+1)d_j/2^{2J} = 1) and the loss of order is a uniform mixture over the permutations; the adjoint is needed for a conjugation by a non-symmetric permutation unitary (inventory planning note on prop-5.4)
--   - correction: (5.75) |ψ_j(α_j,β_j)⟩ = ∑_m α^{j−m}β^{j+m}|j,m,α_j⟩|j,m,β_j⟩ (unnormalized) → normalization of ∑_m α^{(j−m)/2}β^{(j+m)/2}|j,m,α_j⟩|j,m,β_j⟩ (psiSchmidt); reason: by (5.72) the coefficient of |x⟩|x⟩ in |ψ⟩^{⊗n} is α^{(J−m)/2}β^{(J+m)/2} = (αβ)^{(J−j)/2}α^{(j−m)/2}β^{(j+m)/2}; the n = 2 case (5.24), p. 91, reads α|1,−1⟩|1,−1⟩ + β|1,1⟩|1,1⟩ + √(αβ)|1,0⟩|1,0⟩, i.e. square roots; (5.74) weights α^{J−m}β^{J+m} are squared amplitudes; the printed amplitudes give the reduced spectrum ∝ α^{2(j−m)}β^{2(j+m)} and a wrong D↔ for α ≠ 1/2 (n = 2, α = 0.3: the printed amplitudes give D↔(σ) ≈ 0.623, while ΔD↔ = ΔI of clause 3 requires 2H(0.3) − S(σ) ≈ 1.021, the value the corrected amplitudes give)
--   - reading: (5.73) σ = ∑_j p_j|ψ_j(α_j,β_j)⟩⟨ψ_j(α_j,β_j)| with "unnormalized" vectors, and S(tr_A[|ψ_j(1,1)⟩⟨ψ_j(1,1)|]) in (5.76) → only (5.76) is stated, with S of the reduced state of the normalized |ψ_j⟩; reason: (5.73) omits the sum over α_j, β_j; the entropy in (5.76) is that of a state, so the vector is normalized and p_j carries the weight, as in Lemma 5.5
--   - reading: |ψ⟩ arbitrary; the proof sets |ψ⟩ = √α|00⟩ + √β|11⟩ "according to the Schmidt decomposition" (5.72) → arbitrary unit ψ; the formula clause for every real α with det tr_B|ψ⟩⟨ψ| = α(1 − α) (which forces α ∈ [0,1]); reason: σ and D↔ are invariant under U^{⊗n}⊗V^{⊗n}, which commutes with the permutations; the squared Schmidt coefficients are the roots of t² − t + det tr_B|ψ⟩⟨ψ|, and the formula is symmetric in α ↔ β
--   - reading: "the distillable entanglement of the state σ can then be calculated exactly" for every n; for n = 2J + 1 the source says only "analogous fashion" → the explicit formula (5.76) for n = 2J, J ≥ 1; the inequality (5.71) for every n ≥ 1; reason: the source gives a formula only for even n; "can be calculated" has formal content only through that formula
--   - generalization: the basis of (5.48)–(5.49) and the labels α_j = β_j = 1 in (5.76) → every angular-momentum basis (IsSchurWeylBasis) and every choice of labels α_j, β_j; reason: the books basis and labels are an instance; the reduced entropy does not depend on the labels
--   - encoding: D↔ (footnote 2, (2.6)–(2.7)): maximal rate, fidelity with "a maximally entangled state" → distillableLOCC: supremum in EReal of the rates of finite-round LOCC protocols, fidelity with d^{-1/2}∑_k|kk⟩; reason: the maximum is a supremum; every maximally entangled reference state is reached by a local unitary, which LOCC contains; same quantity
--   - encoding: ΔD↔/ΔI ≤ 1 with ΔD↔ = D↔(initial) − D↔(σ), ΔI = S(σ) → D↔(initial) ≤ D↔(σ) + S(σ) in EReal; reason: no division and no EReal subtraction; equivalent wherever the ratio is defined (ΔI > 0, finite D↔); also meaningful at ΔI = 0
--   - encoding: ΔD↔/ΔI = 1 with ΔD↔ = D↔(initial) − D↔(σ), ΔI = S(σ) → D↔(initial) = D↔(σ) + S(σ) in EReal; reason: no division and no EReal subtraction; equivalent wherever the ratio is defined (ΔI > 0, finite D↔); also meaningful at ΔI = 0
--   - encoding: log (ebits), S(ρ) = −tr[ρ log ρ] → Real.logb 2; published vnEntropy (bits); reason: the book uses base-2 logarithms for entropies and ebits (p. 12)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 5.6, p. 98

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
import Definitions.hex_61.hex_05.Def_EisertEntQIT_ClassicalInfo_Distillable
import Definitions.hex_c9.hex_f5.Def_EisertEntQIT_ClassicalInfo_Permuted

namespace EisertEntQIT.ClassicalInfo

open ShadowTomography.QuantumLB

/-- **Proposition 5.6** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 5.6, pp. 98–99, PDF 108–109), with the amplitudes of (5.75)
corrected to the square roots of the Schmidt weights.

Let Alice and Bob share `n` pairs of qubits, each in the same pure state with unit vector
`|ψ⟩ ∈ ℂ² ⊗ ℂ²`, and let `σ = (n!)^{-2} ∑_{π_A, π_B ∈ S_n} (π_A ⊗ π_B)|ψ⟩⟨ψ|^{⊗n}(π_A ⊗ π_B)†`
(5.70). Then
* (exact value, `n = 2J`, `J = 1, 2, …`, Eqs. (5.72)–(5.76)) if `α` and `β = 1 − α` are the
  squared Schmidt coefficients of `|ψ⟩` (the eigenvalues of `tr_B|ψ⟩⟨ψ|`, i.e.
  `det tr_B|ψ⟩⟨ψ| = αβ`; this forces `α ∈ [0, 1]`), then for every angular-momentum basis `|j,m,α_j⟩` of `(ℂ²)^{⊗2J}` and every
  choice of labels `α_j, β_j`,
  `D↔(σ) = ∑_{j=0}^J d_j² p_j S(tr_A[|ψ_j(α_j, β_j)⟩⟨ψ_j(α_j, β_j)|])` with
  `p_j = ∑_{m=−j}^j α^{J−m} β^{J+m}/d_j` (5.74) and `|ψ_j⟩` the normalized
  `∑_m α^{(j−m)/2} β^{(j+m)/2} |j,m,α_j⟩|j,m,β_j⟩` (5.75, corrected);
* (5.71) for every `n = 1, 2, …`: `ΔD↔/ΔI ≤ 1` with `ΔD↔ = D↔(|ψ⟩⟨ψ|^{⊗n}) − D↔(σ)` and
  `ΔI = S(σ)`, stated as `D↔(|ψ⟩⟨ψ|^{⊗n}) ≤ D↔(σ) + S(σ)`;
* with equality for `n = 2`. -/
theorem proposition_5_6 (ψ : Fin 2 × Fin 2 → ℂ) (hψ : EisertEntQIT.ModifiedREE.IsUnitVector ψ) :
    (∀ (J : ℕ), 1 ≤ J → ∀ (α : ℝ),
      (EisertEntQIT.ModifiedREE.trB (EisertEntQIT.ModifiedREE.pureState ψ)).det = ((α * (1 - α) : ℝ) : ℂ) →
      ∀ (e : SWIndex J → Qubits (2 * J) → ℂ), IsSchurWeylBasis J e →
      ∀ (a b : (j : Fin (J + 1)) → Fin (spinMultiplicity J j)),
        EisertEntQIT.ModifiedREE.distillableLOCC (forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) (2 * J))) =
          ((∑ j : Fin (J + 1), (spinMultiplicity J j : ℝ) ^ 2 * weightSchmidt J j α *
            vnEntropy (EisertEntQIT.ModifiedREE.trA (EisertEntQIT.ModifiedREE.pureState (psiSchmidt e α j (a j) (b j)))) : ℝ) : EReal)) ∧
    (∀ n : ℕ, 1 ≤ n →
      EisertEntQIT.ModifiedREE.distillableLOCC (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) n) ≤
        EisertEntQIT.ModifiedREE.distillableLOCC (forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) n)) +
          ((vnEntropy (forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) n)) : ℝ) : EReal)) ∧
    EisertEntQIT.ModifiedREE.distillableLOCC (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) 2) =
      EisertEntQIT.ModifiedREE.distillableLOCC (forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) 2)) +
        ((vnEntropy (forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState ψ) 2)) : ℝ) : EReal) := by sorry

end EisertEntQIT.ClassicalInfo
