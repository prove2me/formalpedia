-- Prove2me | Theorems.hex_e5.hex_9f.Thm_ModiDiscord_dqc1_classical
-- name    : ModiDiscord.dqc1_classical
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:53.008723+00:00
-- url     : https://prove2.me/theorems/e59fceb2-57bf-5495-8bfa-6f984c999390
-- title:
--   Sec. VI.B.2, Eq. (115) — the DQC1 output is separable, and has no discord iff $U=e^{i\varphi}V$ with $V$ Hermitian, $V^2=\mathbb 1$
-- statement:
--   For $\alpha=1$ and an $n$-qubit unitary $U=\sum_je^{i\varphi_j}|u_j\rangle\langle u_j|$ (any orthonormal eigenbasis): $\Omega_f=2^{-(n+1)}\sum_j|a_j\rangle\langle a_j|\otimes|u_j\rangle\langle u_j|$ with $|a_j\rangle=|0\rangle+e^{i\varphi_j}|1\rangle$ (Eq. (115)); $\Omega_f$ is separable across $C:T$; $S(\Omega_f)=n$ for every unitary; the discord measured on $T$ vanishes, $D(C|T)=0$; and $\Omega_f$ is classical on $C$ (classical-quantum: zero discord $D(T|C)$) iff it is classical-classical iff $U=e^{i\varphi}V$ for a Hermitian $V$ with $V^2=\mathbb 1$.
--
--   Differences from the source:
--   - reading: 'the class of unitary matrices which do not produce discord … are of the form U = e^{iφ}V with V² = 1' (the page shows ⇐) → iff, both for classical-quantum (zero discord measured on C) and for classical-classical Ω_f; reason: 'the class' names exactly the unitaries without discord; the converse holds because |a_j⟩⟨a_j| and |a_k⟩⟨a_k| commute only when e^{iφ_j} = ±e^{iφ_k}
--   - encoding: an n-qubit unitary → n : ℕ arbitrary, target register Fin n → Fin 2; reason: n = 0 (U a phase) is included and the statement holds there; every n ≥ 1 is the source's case
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. VI.B.2, Eq. (115), p. 38

import Definitions.hex_27.hex_ed.Def_ModiDiscord_DQC1
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses
import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Correlations in DQC1, Eq. (115)** (Modi et al., arXiv:1112.6238v3, Sec. VI.B.2, p. 38). For
`α = 1` and an `n`-qubit unitary `U = Σ_j e^{iφ_j} |u_j⟩⟨u_j|` (any orthonormal eigenbasis):
`Ω_f = 2^{−(n+1)} Σ_j |a_j⟩⟨a_j| ⊗ |u_j⟩⟨u_j|` with `|a_j⟩ = |0⟩ + e^{iφ_j}|1⟩` (115); `Ω_f` is
separable across `C : T`; its entropy is `S(Ω_f) = n` for every unitary; its discord measured on
`T` vanishes, `D(C|T) = 0`; and `Ω_f` has no discord — it is classical on `C` (classical-quantum),
equivalently classical-classical — iff `U = e^{iφ} V` with `V` Hermitian and `V² = 𝟙`. -/
theorem dqc1_classical (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    (∀ (u : OrthonormalBasis (Fin n → Fin 2) ℂ (EuclideanSpace ℂ (Fin n → Fin 2)))
        (φ : (Fin n → Fin 2) → ℝ),
        (∀ j, U *ᵥ (fun x => u j x) = fun x => Complex.exp ((φ j : ℂ) * Complex.I) * u j x) →
        dqc1Output 1 U = ((2 : ℂ) ^ (n + 1))⁻¹ • ∑ j,
          Matrix.vecMulVec ![1, Complex.exp ((φ j : ℂ) * Complex.I)]
              (star ![1, Complex.exp ((φ j : ℂ) * Complex.I)]) ⊗ₖ basisProj u j) ∧
    MadhokDiscord.IsSeparable (dqc1Output 1 U) ∧
    QAlgorithms.vnEntropy (dqc1Output 1 U) = n ∧
    MadhokDiscord.discord (dqc1Output 1 U) = 0 ∧
    (NoLocalBroadcast.Broadcast.IsClassicalQuantum (dqc1Output 1 U) ↔
      ∃ (φ : ℝ) (V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), V.IsHermitian ∧ V * V = 1 ∧
        U = Complex.exp ((φ : ℂ) * Complex.I) • V) ∧
    (NoLocalBroadcast.Broadcast.IsClassicalClassical (dqc1Output 1 U) ↔
      ∃ (φ : ℝ) (V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), V.IsHermitian ∧ V * V = 1 ∧
        U = Complex.exp ((φ : ℂ) * Complex.I) • V) := by sorry

end ModiDiscord
