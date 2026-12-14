-- Prove2me | Theorems.hex_fa.hex_08.Thm_PauliPureTomo_fact_8
-- name    : PauliPureTomo.fact_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:58.955482+00:00
-- url     : https://prove2.me/theorems/fa0867b5-271e-532e-9b77-21a088879ce2
-- title:
--   Fact 8 — $\gamma\mapsto\Delta(\theta,\gamma)$ is unimodal, 1-Lipschitz and 16-regularized
-- statement:
--   Let $|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle$ be $m$-qubit pure states and $|\psi_x\rangle$ an $(m+1)$-qubit pure state, and $\Delta(\theta,\gamma)=d_F(|\chi(\theta,\gamma)\rangle,|\psi_x\rangle)$. For every $\theta\in[0,\pi/2]$ the function $g_\theta(\gamma):=\Delta(\theta,\gamma)$ is unimodal (at most one turning point) on every interval of length at most $\pi$, $1$-Lipschitz on $\mathbb R$, and $16$-regularized on every interval of length at most $\pi$.
--
--   Differences from the source:
--   - generalization: the estimates and conditional state of a node of the tree → arbitrary unit vectors $\hat\psi_{x0},\hat\psi_{x1}$ on $m$ qubits and $\psi_x$ on $m+1$ qubits; reason: the node objects are such vectors; the proof uses only that they are unit vectors
--   - reading: “unimodal on every interval of length at most $\pi$” → at most one turning point on every closed interval of length at most $\pi$ (`IsSingleTurnOn`: valley- or hill-shaped); reason: the paper never defines unimodal; its proof (p. 27) shows “at most one extremum in the interior”, and the valley reading is false ($\sqrt{A-B\cos t}$, $B>0$, peaks at $\pi$ inside $[\pi/2,3\pi/2]$)
--   - reading: “16-regularized” with no interval named → 16-regularized on every closed interval of length at most $\pi$; reason: the proof derives it from Lemma 25(3), which gives exactly this, and Lemma 5 applies it on $[0,\pi]$ and $[\pi,2\pi]$; the unrestricted reading on longer intervals is a moderator question
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Fact 8, p. 10 (proof p. 28)

import Mathlib
import Definitions.hex_ef.hex_ea.Def_PauliPureTomo_Delta
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Fact 8, arXiv:2601.04444v2, p. 10: for every `θ ∈ [0, π/2]`, `g_θ(γ) = ∆(θ,γ)` has at most
one turning point ("unimodal") on every interval of length at most `π`, is 1-Lipschitz, and is
16-regularized (on every interval of length at most `π`). -/
theorem fact_8 {m : ℕ} (φ₀ φ₁ : Vec m) (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsSingleTurnOn (fun γ => Delta φ₀ φ₁ ψ θ γ) (Set.Icc u (u + w))) ∧
    LipschitzWith 1 (fun γ => Delta φ₀ φ₁ ψ θ γ) ∧
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsRegularizedOn 16 (fun γ => Delta φ₀ φ₁ ψ θ γ) (Set.Icc u (u + w))) := by sorry

end PauliPureTomo
