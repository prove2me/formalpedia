-- Prove2me | Theorems.hex_ec.hex_34.Thm_QIPCPQMA_lemma_6_8
-- name    : QIPCPQMA.lemma_6_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:26.053943+00:00
-- url     : https://prove2.me/theorems/ec34d4b6-bae2-5857-8417-9429c18a7321
-- title:
--   Lemma 6.8 — $\|W''\psi-W'\psi\|^2$ is bounded by the high-weight part (corrected: notation $W''_{\tilde f}\to W''_{f}$)
-- statement:
--   There is a universal constant $K_0>0$ such that, in the setting of Section 3, for every state $|\psi\rangle=\sum_{(a,b)\in\mathcal S}\alpha_{a,b}X(a)Z(b)|\eta_{a,b}\rangle$ with unit codewords $|\eta_{a,b}\rangle$ and every Boolean $f:\mathbb F_2^{B_q}\to\mathbb F_2$,
--
--   $$\big\|W''_{f}|\psi\rangle-W'_{f}|\psi\rangle\big\|^2\ \le\ K_0\sum_{(a,b)\in\mathcal S}1\big(\mathrm{wt}_{cent}(X(a)Z(b))\ge\eta_qd_q\big)|\alpha_{a,b}|^2.$$
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - correction: W''_{f̃,W} (Lemmas 6.6, 6.8) → W''_{f,W} of Notation 3.4, which applies f̃(x) = f(K E_W x) once; reason: notation: Notation 3.4 (PDF 22) builds f̃ from f, and f̃ has domain F_2^{B_W}, not F_2^{B_q}; the proof (PDF 30) evaluates f(K E_W D_W(·))
--   - encoding: operators act on the register T of B_W qubits initialized to |0⟩ (Notation 3.4, eq. (3)) → T is kept implicit: on T = |0⟩ the operator is the diagonal phase (−1)^{f(K E_W D_W(·))} in the basis S_W|w⟩; reason: T starts in |0⟩ and is returned to |0⟩, so the action on the other registers and every norm are unchanged
--   - encoding: D_q is called a unitary (Remark 2.16) → D_q is the isometry of Definition 2.15 into L ⊗ (syndrome register of c_Z + c_X qubits); W'_{f,W} = D_q^† (W_f)_L D_q; reason: the syndrome register has c_X + c_Z ≥ M − B_q qubits, so D_q is unitary only for independent check rows; W' is the same operator either way
--   - encoding: Θ(1) (resp. Θ(·)) upper bound → ∃ K₀ > 0 chosen before all data (code, block size, state, prover, f); reason: the constant is universal; quantifying it first prevents an instance-dependent constant
--   - reading: {|η_{a,b}⟩} a family of codewords → unit vectors |η_{a,b}⟩ ∈ C for (a,b) ∈ 𝒮; reason: as in Lemma 2.12, from which the decomposition comes; with non-unit codewords |α_{a,b}|² is not the weight of the component and the bound fails
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 28, PDF 31, Lemma 6.8

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

namespace QIPCPQMA

open Classical

open Matrix

/-- arXiv:2606.09588v1, Lemma 6.8 (p. 28, PDF 31). There is a universal constant `K₀ > 0` (the
`Θ(1)`) such that, in the setting of Section 3, for every state
`ψ = ∑_{(a,b)∈𝒮} α_{a,b} X(a)Z(b)|η_{a,b}⟩` with unit codewords `|η_{a,b}⟩` and every Boolean
`f : 𝔽₂^{B_q} → 𝔽₂`,
`‖W''_{f} ψ − W'_{f} ψ‖² ≤ K₀ ∑_{(a,b)∈𝒮} 1(wt_cent(X(a)Z(b)) ≥ η_q d_q) |α_{a,b}|²`. -/
theorem lemma_6_8 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (α : F2Vec C.M × F2Vec C.M → ℂ)
      (η : F2Vec C.M × F2Vec C.M → QVec C.M),
      (∀ ab ∈ repSet C.HX C.HZ, InCode C.HX C.HZ (η ab) ∧ nsq (η ab) = 1) →
      ∀ ψ : QVec C.M,
      ψ = ∑ ab ∈ repSet C.HX C.HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) →
      nsq ψ = 1 → ∀ f : F2Vec C.B → ZMod 2,
      nsq (C.obsWDoublePrime W f *ᵥ ψ - obsWPrime C.HX C.HZ C.G W f *ᵥ ψ) ≤
        K₀ * ∑ ab ∈ repSet C.HX C.HZ,
          (if BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2) then 0 else ‖α ab‖ ^ 2) := by sorry

end QIPCPQMA
