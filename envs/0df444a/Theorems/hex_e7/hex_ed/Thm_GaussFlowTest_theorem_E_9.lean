-- Prove2me | Theorems.hex_e7.hex_ed.Thm_GaussFlowTest_theorem_E_9
-- name    : GaussFlowTest.theorem_E_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:19.834621+00:00
-- url     : https://prove2.me/theorems/e7eda6c9-b232-5d57-a372-40b9298d6545
-- title:
--   Theorem E.9 — in a fixed parity (resp. particle-number) sector, non-target critical points have negative curvature; local minima = targets
-- statement:
--   For every $n$: for the Gaussian test restricted to the parity-$\sigma$ sector, every critical point (on the unit sphere of the sector) outside $G_F^\sigma$ admits a smooth path of normalized states in the sector along which $R_{GF,2}$ has a strictly negative second derivative, and a unit vector of the sector is a local minimum of $R_{GF,2}$ on the sector's sphere iff it lies in $G_F^\sigma$. The same holds for the Slater test $R_{S,2}$ in the $k$-particle sector with the $k$-particle Slater determinants.
--
--   Differences from the source:
--   - encoding: critical points and local minima on a sector → `IsSphereCriticalIn` and `IsLocalMinOn` on the unit sphere of the sector; reason: the source's notions restricted to the sector
-- source:
--   arXiv:2609.40270v1, Theorem E.9, p. 52

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem E.9** (negative second derivative away from fermionic targets), arXiv:2609.40270v1,
p. 52. For Gaussian testing in either fixed parity sector, and Slater testing at fixed particle
number: every critical point (on the unit sphere of the sector) outside the target family admits a
smooth path of normalized states of the sector along which the rejection has strictly negative second
derivative; the targets are exactly the local minima of the rejection on the sector's unit sphere. -/
theorem theorem_E_9 (n : ℕ) :
    (∀ (σ : Fin 2) (ψ : Ell2 (Qubits n)), ‖ψ‖ = 1 → ψ ∈ paritySector n σ →
      IsSphereCriticalIn (paritySector n σ) (rejProb (testGf n)) ψ → ψ ∉ GFsig n σ →
        HasNegCurvatureCurve (paritySector n σ) (rejProb (testGf n)) ψ) ∧
    (∀ (σ : Fin 2) (ψ : Ell2 (Qubits n)), ‖ψ‖ = 1 → ψ ∈ paritySector n σ →
      (IsLocalMinOn (rejProb (testGf n)) ({φ | ‖φ‖ = 1} ∩ (paritySector n σ : Set (Ell2 (Qubits n)))) ψ ↔
        ψ ∈ GFsig n σ)) ∧
    (∀ (k : ℕ) (ψ : Ell2 (Qubits n)), ‖ψ‖ = 1 → ψ ∈ numberSector n k →
      IsSphereCriticalIn (numberSector n k) (rejProb (testS2 n)) ψ → ψ ∉ slaterK n k →
        HasNegCurvatureCurve (numberSector n k) (rejProb (testS2 n)) ψ) ∧
    (∀ (k : ℕ) (ψ : Ell2 (Qubits n)), ‖ψ‖ = 1 → ψ ∈ numberSector n k →
      (IsLocalMinOn (rejProb (testS2 n)) ({φ | ‖φ‖ = 1} ∩ (numberSector n k : Set (Ell2 (Qubits n)))) ψ ↔
        ψ ∈ slaterK n k)) := by sorry

end GaussFlowTest
