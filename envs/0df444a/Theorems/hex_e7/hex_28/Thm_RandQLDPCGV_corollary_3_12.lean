-- Prove2me | Theorems.hex_e7.hex_28.Thm_RandQLDPCGV_corollary_3_12
-- name    : RandQLDPCGV.corollary_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:07.06164+00:00
-- url     : https://prove2.me/theorems/e7289d7e-dd71-5480-8b45-c16aa077c6e3
-- title:
--   Corollary 3.12 — general memoryless channels
-- statement:
--   Let $\mathcal N$ be a single-qudit channel with Pauli part $P_{\mathcal N}$, and let $0<R<1-H_p(P_{\mathcal N})$. There are $\gamma>0$, $c>0$ and $N_0$ such that the following holds for every $N=mn\ge N_0$ with $Rn\in\mathbb N$ and every $[[n,Rn]]_{p^m}$ outer code $L_{\rm out}$ whose Random-Model-1 ensemble satisfies (1) with this $\gamma$. For any choice of bases $u_1(\Phi),\dots,u_t(\Phi)$ of $L_{\rm con}(\Phi)$ and $s\in\mathbb F_p^t$, let
--   $$C_{\Phi,s}=\{|\psi\rangle:P(u_j)|\psi\rangle=\omega_p^{s_j}|\psi\rangle\ \forall j\in[t]\}.$$
--   Then every $C_{\Phi,s}$ is a rate-$R$ code ($\dim C_{\Phi,s}=p^{RN}$), and there are recovery channels $\mathcal R_{\Phi,s}$ such that a uniformly random pair $(\Phi,s)$ satisfies
--   $$F_e\big(C_{\Phi,s},\mathcal R_{\Phi,s}\circ\mathcal N^{\otimes N}\big)\ge1-e^{-cn}$$
--   with probability at least $1-e^{-cn}$.
--
--   Shifted codes of the rate-one ensemble thus correct general memoryless noise at rates up to $1-H_p(P_{\mathcal N})$.
--
--   Differences from the source:
--   - generalization: "the rate-one ensemble {L_con(Φ)}_Φ of Corollary 3.9" → every Random-Model-1 ensemble of rate R satisfying Eq. (1) with γ = γ(𝒩, R) depending on the channel 𝒩 and R; reason: the proof uses only Corollary 3.9, which uses only Eq. (1); Theorem 3.1 provides such ensembles
--   - reading: P(u) defined "up to a scalar phase" → phase-fixed Paulis (i^{a·b}X(a)Z(b) for p = 2); reason: otherwise C_{Φ,s} can be {0} for p = 2 and the rate claim fails
--   - reading: "with probability 1 − exp(−Ω(n))", "F_e ≥ 1 − exp(−Ω(n))" → ∃ c > 0, N_0 with both bounds e^{−cn}; reason: standard reading
--   - encoding: recovery maps R_{Φ,s} → Kraus families with a common number r_0 of Kraus operators; reason: every channel on a finite space has a Kraus representation with at most (dim)² operators
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Corollary 3.12, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Definitions.hex_63.hex_a4.Def_RandQLDPCGV_Quantum

namespace RandQLDPCGV

open Matrix

/-- Corollary 3.12 (arXiv:2610.02648v1, p. 16), for every Random-Model-1 ensemble satisfying Eq. (1):
for a single-qudit channel `N` and a rate `R < 1 − H_p(P_N)` there are `γ > 0` and `c > 0` such that
for every large `N = mn`, if `{Φ(L_out)}_Φ` has rate `R` and satisfies Eq. (1) with this `γ`, then for
any choice of bases `u(Φ)` of `L_con(Φ)`, every shifted code `C_{Φ,s}` has dimension `p^{RN}`, and
there are recovery channels `R_{Φ,s}` such that a uniformly random pair `(Φ, s)` satisfies
`F_e(C_{Φ,s}, R_{Φ,s} ∘ N^{⊗N}) ≥ 1 − exp(−cn)` with probability at least `1 − exp(−cn)`. -/
theorem corollary_3_12 {p : ℕ} [Fact p.Prime] {r : ℕ} (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ)
    (hK : IsChannel K) (R : ℝ) (hR0 : 0 < R) (hR : R < 1 - entropyP p (pauliPart K)) :
    ∃ γ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ m * n → ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      (∀ z : QV p (Fin n × Fin m),
        unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
          (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) →
      ∀ (t : ℕ) (u : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Fin t → QV p (Fin n × Fin m)),
      (∀ Φ ∈ model1Space p (Fin n) (Fin m), LinearIndependent (ZMod p) (u Φ) ∧
        Submodule.span (ZMod p) (Set.range (u Φ)) = model1Code Lout Φ) →
      (∀ Φ ∈ model1Space p (Fin n) (Fin m), ∀ s : Fin t → ZMod p,
        Module.finrank ℂ (shiftedCode (u Φ) s) = p ^ (m * k)) ∧
      ∃ (r₀ : ℕ) (Rec : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → (Fin t → ZMod p) →
          Fin r₀ → Matrix (Fin n × Fin m → ZMod p) (Fin n × Fin m → ZMod p) ℂ),
        (∀ Φ s, IsChannel (Rec Φ s)) ∧
        1 - Real.exp (-c * n) ≤ unifProb (model1Space p (Fin n) (Fin m) ×ˢ Set.univ)
          (fun x => 1 - Real.exp (-c * n) ≤ entFidelity (codeState (shiftedCode (u x.1) x.2))
            (composeKraus (Rec x.1 x.2) (tensorKraus (ι := Fin n × Fin m) K))) := by sorry

end RandQLDPCGV
