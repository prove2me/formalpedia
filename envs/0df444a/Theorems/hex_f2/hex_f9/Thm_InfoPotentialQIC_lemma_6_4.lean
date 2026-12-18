-- Prove2me | Theorems.hex_f2.hex_f9.Thm_InfoPotentialQIC_lemma_6_4
-- name    : InfoPotentialQIC.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:03.92969+00:00
-- url     : https://prove2.me/theorems/f2f9484a-a5a8-56e5-918e-40a7f03d4cfb
-- title:
--   Lemma 6.4 — reduction of the terminal potential change to the $4\times4$ state on $R_X\otimes Q$
-- statement:
--   For a valid safe protocol with inputs in $\{0,1\}^2$, unitaries $U_A,U_B$ on the final workspaces and $p\in[0,1]$, let $\rho_r(p)$ be the final state of the corrected protocol (Lemma 6.2) and $\rho_0(p)$ the initial state under $\mu_p$, reduced to $T=R_X$, $K=R_YYB$, and $\hat\rho_j(p)=\operatorname{Tr}_{XAB}\rho_j(p)$ on $T\otimes Q$, $Q=\operatorname{span}\{|00\rangle,|11\rangle\}\subset R_YY$. With $\alpha=\operatorname{diag}(2/3,1/3)$,
--   $$V(\rho_r(p))-V(\rho_0(p))\ge V(\hat\rho_r(p))-V(\hat\rho_0(p)).$$
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - generalization: the protocol of Section 6 (computing AND with worst-case error ≤ ε) and the unitaries of Lemma 6.2 → every valid safe protocol on {0,1}² and every pair of unitaries U_A, U_B; reason: the proof uses only monotonicity under tracing B (Lemma 3.3) and the product form of the initial state; the paper's protocol and unitaries are an instance
--   - encoding: Q = span{|00⟩, |11⟩} ⊂ R_Y Y with basis |0⟩_Q = |00⟩, |1⟩_Q = |11⟩ → entries of Tr_B ρ with R_Y = Y, indexed by Y; reason: for a safe protocol the state on R_Y Y is supported on Q
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 6.4, p. 22

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.4, p. 22. The potential changes of the full and
reduced states satisfy `V(ρ_r(p)) − V(ρ_0(p)) ≥ V(ρ̂_r(p)) − V(ρ̂_0(p))`, where `ρ_r(p)` is the final
state after the local unitaries of Lemma 6.2, `ρ_0(p)` the initial state, and
`ρ̂_j(p) = Tr_{XAB} ρ_j(p)` on `T = R_X`, `Q = R_Y Y` (restricted to `span{|00⟩, |11⟩}`). -/
theorem lemma_6_4 {O : Type} [Fintype O] (P : SafeProtocol Bool Bool O) (hP : P.IsValid)
    (UA : Matrix P.steps.finA P.steps.finA ℂ) (UB : Matrix P.steps.finB P.steps.finB ℂ)
    (hUA : IsUnitaryMat UA) (hUB : IsUnitaryMat UB) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    infoPotential alphaAND (reduceToTQ (P.finalTKCorrected UA UB p)) -
        infoPotential alphaAND (reduceToTQ (P.initTK p)) ≤
      infoPotential alphaAND (P.finalTKCorrected UA UB p) - infoPotential alphaAND (P.initTK p) := by sorry

end InfoPotentialQIC
