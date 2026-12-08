-- Prove2me | Theorems.hex_e2.hex_7a.Thm_QCMILowerBound_trace_bound
-- name    : QCMILowerBound.trace_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:10.330346+00:00
-- url     : https://prove2.me/theorems/e27a89c3-34ca-56c1-98de-304614c194c8
-- title:
--   Trace bound (Section 2, PDF 5) — $\operatorname{Tr}\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)\le 1$
-- statement:
--   Let $\rho=\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional) whose marginals $\rho_{AB}$ and $\rho_{BC}$ are positive definite. Then
--   $$\operatorname{Tr}\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)\le 1,$$
--   with the natural logarithm and identities tensored onto the subsystem operators.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type; register order A, B, C fixed once for the mission
--   - encoding: subsystem operators with identity factors suppressed (p. 2: log ρ_AB means log ρ_AB ⊗ 1_C) → padAB X = X ⊗ 1_C, padBC X = 1_A ⊗ X, padB X = 1_A ⊗ X ⊗ 1_C; reason: the paper's own convention made explicit
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: 'for a tripartite state ρ_ABC', with log ρ_AB, log ρ_BC, log ρ_B printed (undefined for singular marginals) → hypotheses: ρ_AB and ρ_BC positive definite (then ρ_B is positive definite); reason: the widest domain on which every printed logarithm is defined; no printed logarithm is evaluated at a singular matrix
--   - encoding: Tr exp(⋯) of a Hermitian exponent (a positive real number) → real part of the complex trace; reason: the trace of a positive definite matrix is real, so taking the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Trace bound (Section 2, PDF 5), p. 5

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, trace bound (Section 2, p. 5). For every density matrix
`ρ = ρ_ABC` (register order `A × (B × C)`) whose marginals `ρ_AB`, `ρ_BC` are positive definite,
`Tr exp(log ρ_AB + log ρ_BC − log ρ_B) ≤ 1` (identities tensored in; the trace of the positive
definite matrix `exp(⋯)` is real, its real part is taken). -/
theorem trace_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hAB : (margAB ρ).PosDef) (hBC : (margBC ρ).PosDef) :
    (mexp (padAB (mlog (margAB ρ)) + padBC (mlog (margBC ρ)) -
      padB (mlog (margB ρ)))).trace.re ≤ 1 := by sorry

end QCMILowerBound
