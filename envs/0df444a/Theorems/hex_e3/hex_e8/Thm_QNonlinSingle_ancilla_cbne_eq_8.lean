-- Prove2me | Theorems.hex_e3.hex_e8.Thm_QNonlinSingle_ancilla_cbne_eq_8
-- name    : QNonlinSingle.ancilla_cbne_eq_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:18.126048+00:00
-- url     : https://prove2.me/theorems/e3e883f2-6bc5-5bcc-bb6a-f7c630608ce7
-- title:
--   Eq. (8) — with ⌈log₂(c₁𝔅/(dϵ²))⌉ ancillas, CBNE needs one setting and O(𝔅/ϵ²) samples
-- statement:
--   For every constant integer $t\ge1$ and $\delta\in(0,1)$ there are constants $c_1,c_2,C,C'>0$ (depending only on $t,\delta$) such that for every $d=2^n$, state $\rho$, Hermitian $O$ with $\|O\|\le1$ and $0<\epsilon<1$ with $d<c_1\mathfrak B/\epsilon^2$: append $n_a=\lceil\log_2(c_1\mathfrak B/(d\epsilon^2))\rceil$ ancilla qubits in $\rho_a=|0^{n_a}\rangle\langle0^{n_a}|$ and run the CBNE experiment on $\tilde\rho=\rho\otimes\rho_a$ with a unitary $2(t+1)$-design on the $n+n_a$ qubits, $N_U=1$ setting and $N_M=\lceil c_2\,2^{n_a}d\rceil$ shots. Post-processing the traceless part with $O_0\otimes\rho_a$ (Algorithm 1, Steps 7–11 in the enlarged system) and setting $\hat o_k=\hat o^{(0)}_k+\operatorname{tr}(O)\hat p_k/d$, the protocol returns with probability at least $1-\delta$ estimates with $|\hat o_k-\operatorname{tr}(O\rho^k)|\le\epsilon$ ($k=1..t$) and $|\hat p_k-p_k|\le\epsilon$ ($k=2..t$). Moreover $\operatorname{tr}(\tilde O\tilde\rho^k)=\operatorname{tr}(O\rho^k)$ for $\tilde O=O\otimes\rho_a$, $n_a\le2\log_2(1/\epsilon)+C$, and $N_UN_M\le C'\mathfrak B/\epsilon^2$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: ℰ forms a unitary 2(t+1)-design: Φ_ℰ = Φ_H for the 2(t+1)-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2(t+1)) (published: equal moment operators E[U^{⊗2(t+1)} ⊗ Ū^{⊗2(t+1)}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U_s i.i.d. from ℰ; given U_s, N_M outcomes i.i.d. with Born probabilities ⟨b|U_sρU_s†|b⟩ → cbneLaw ν ρ N_U N_M: Σ over outcome arrays of (Π_s ν)-densities Π_{s,i} Pr_ρ(b_{s,i}|U_s); the probability of the success set; reason: the measure is exactly the law of (U_s, b_{s,i}) described in Algorithm 1 and SM p. 3
--   - reading: 'the CBNE protocol is then executed within the extended system ρ̃ = ρ ⊗ ρ_a and observable Õ = O ⊗ ρ_a' → same experiment on ρ̃; the traceless part is post-processed with O₀ ⊗ ρ_a (traceless, tr((O₀⊗ρ_a)²) = tr(O₀²)) and ô_k = ô^{(0)}_k + tr(O)p̂_k/d; reason: Algorithm 1 applied literally to Õ uses Õ₀ = Õ − tr(Õ)𝟙/(2^{n_a}d), whose tr(Õ₀²) ≈ tr(O)²/d can be of order d (O = 𝟙), so Theorem 1 would not give N_U = 1; with O₀ ⊗ ρ_a the parameter 𝔅 is unchanged and footnote [68]'s claims follow; the target identity tr(Õρ̃^t) = tr(Oρ^t) is stated as printed
--   - reading: N_U = 1 and 'preserving the overall sample cost', N_UN_M = O(𝔅/ϵ²) (footnote [68]); c₁ the constant of Theorem 1 → explicit N_M = ⌈c₂ 2^{n_a} d⌉ (Theorem 1's choice in the enlarged system, with min{Ξ̃^{1/t},1} ≤ 1), N_U = 1, and N_U N_M ≤ C'𝔅/ϵ², with fresh constants for t, δ; reason: the paper states the shot count only through Theorem 1 and the O(·) cost; the constants are existentially quantified once, as in Theorem 1
-- source:
--   arXiv:2605.09958v2, Eq. (8) and footnote [68], p. 3 (PDF 3, 9)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Eq. (8) and footnote [68], p. 3 (PDF 3, 9): single-setting CBNE with
ancillas. For every `t ≥ 1` and `δ ∈ (0,1)` there are constants `c₁, c₂, C, C' > 0` such that if
`d < c₁𝔅/ϵ²`, appending `n_a = ⌈log₂(c₁𝔅/(dϵ²))⌉` ancilla qubits in `ρ_a = |0^{n_a}⟩⟨0^{n_a}|`
and running CBNE on `ρ̃ = ρ ⊗ ρ_a` with a unitary `2(t+1)`-design on the `n + n_a` qubits,
`N_U = 1` and `N_M = ⌈c₂ 2^{n_a} d⌉` (traceless part post-processed with `O₀ ⊗ ρ_a`, then
`ô_k = ô^{(0)}_k + tr(O)p̂_k/d`) returns with probability at least `1 − δ` all `tr(Oρ^k)`
(`k = 1, …, t`) and `p_k` (`k = 2, …, t`) within `ϵ`; moreover `tr(Õρ̃^k) = tr(Oρ^k)` for
`Õ = O ⊗ ρ_a`, `n_a ≤ 2 log₂(1/ϵ) + C` and `N_U N_M ≤ C'𝔅/ϵ²`. -/
theorem ancilla_cbne_eq_8 (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ C C' : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ 0 < C' ∧
      ∀ (n na : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) (μH ν : Measure (U (2 ^ (n + na))))
        [IsProbabilityMeasure ν] (NM : ℕ),
        IsDensity ρ → O.IsHermitian → opNorm O ≤ 1 → 0 < ε → ε < 1 →
        (2 ^ n : ℝ) < c₁ * frakB O / ε ^ 2 →
        na = ⌈Real.logb 2 (c₁ * frakB O / ((2 ^ n : ℝ) * ε ^ 2))⌉₊ →
        IsHaarProb μH → IsExactDesign μH ν (2 * (t + 1)) →
        NM = ⌈c₂ * (2 ^ na : ℝ) * (2 ^ n : ℝ)⌉₊ →
        ENNReal.ofReal (1 - δ) ≤
          cbneLaw ν (qubitKron ρ (ancZero na)) 1 NM
            {ω | (∀ k ∈ Finset.Icc 1 t,
                |o0Hat (qubitKron (traceless O) (ancZero na)) ω k +
                  O.trace.re * pHat ω k / (2 ^ n : ℝ) - obsMoment O ρ k| ≤ ε) ∧
              (∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε)} ∧
        (∀ k : ℕ, obsMoment (qubitKron O (ancZero na)) (qubitKron ρ (ancZero na)) k =
          obsMoment O ρ k) ∧
        (na : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + C ∧
        ((1 * NM : ℕ) : ℝ) ≤ C' * frakB O / ε ^ 2 := by sorry

end QNonlinSingle
