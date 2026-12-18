-- Prove2me | Theorems.hex_f5.hex_d2.Thm_StabPolytopeMagic_eq_E3
-- name    : StabPolytopeMagic.eq_E3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:07.880111+00:00
-- url     : https://prove2.me/theorems/f5d24bca-5f01-581b-85e6-d6676b79452b
-- title:
--   Eqs. (E2)-(E3) (proof of Theorem 5) — $\mathbb E(\rho\otimes\rho)=(kI+S)/(d(dk+1))$ and $\mathbb E\|P_EX\|_2^2=\dim E/(d(dk+1))$
-- statement:
--   Let $n,k\ge1$, $d=2^n$, $\rho\sim\pi_{d,k}$ and $X=\rho-I/d$. Then
--
--   (E2) $\mathbb E(\rho\otimes\rho)=\dfrac{k\,I_{d^2}+S}{d(dk+1)}$, where $S$ is the swap operator on $\mathbb C^d\otimes\mathbb C^d$;
--
--   for every traceless Hermitian $A$ with $\mathrm{Tr}(A^2)=1$, $\mathbb E[\mathrm{Tr}(A\rho)^2]=\dfrac{1}{d(dk+1)}$;
--
--   (E3) for every real subspace $E$ of the traceless Hermitian space with $\dim E=q$ and $P_E$ the Hilbert–Schmidt orthogonal projection onto $E$, $\mathbb E\|P_EX\|_2^2=\dfrac{q}{d(dk+1)}$.
--
--   Differences from the source:
--   - encoding: E(ρ ⊗ ρ) as an operator identity → entrywise: for all (i,j),(i',j'), E[ρ_{ii'} ρ_{jj'}] = (k δ + δ_{ij'} δ_{ji'})/(d(dk+1)) (Kronecker product, swap S_{(i,j),(i',j')} = δ_{ij'}δ_{ji'}); reason: an operator identity is the identity of all its matrix entries
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (E3) (proof of Theorem 5), p. 10

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eqs. (E2)-(E3) (proof of Theorem 5), arXiv:2609.03944v3, p. 10. For `ρ ∼ π_{d,k}`, `d = 2^n`:
`E(ρ ⊗ ρ) = (k I_{d²} + S)/(d(dk+1))` with `S` the swap on `ℂ^d ⊗ ℂ^d` (E2); for every traceless
Hermitian `A` with `Tr(A²) = 1`, `E[Tr(Aρ)²] = 1/(d(dk+1))`; and for every real subspace `E` of the
traceless Hermitian space with `dim E = q`, `E‖P_E X‖₂² = q/(d(dk+1))`, `X = ρ − I/d`, `P_E` the
Hilbert–Schmidt orthogonal projection (E3). -/
theorem eq_E3 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∀ a b : QAlgorithms.Qubits n × QAlgorithms.Qubits n,
      ∫ ρ, Matrix.kroneckerMap (· * ·) ρ ρ a b ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        ((k : ℂ) * (1 : Matrix (QAlgorithms.Qubits n × QAlgorithms.Qubits n)
            (QAlgorithms.Qubits n × QAlgorithms.Qubits n) ℂ) a b +
          (if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0)) /
        ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1))) ∧
    (∀ A : Mat n, A.IsHermitian → A.trace = 0 → (A * A).trace.re = 1 →
      ∫ ρ, ((A * ρ).trace.re) ^ 2 ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1))) ∧
    ∀ E : Submodule ℝ (Coord n),
      ∫ ρ, ‖E.starProjection (pauliCoord n (ρ - maxMixed n))‖ ^ 2
          ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        (Module.finrank ℝ E : ℝ) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) := by sorry

end StabPolytopeMagic
