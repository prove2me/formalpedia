-- Prove2me | Theorems.hex_f0.hex_2e.Thm_IndistCorr_eq_17_fermion_concurrence_zero
-- name    : IndistCorr.eq_17_fermion_concurrence_zero
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:18.003379+00:00
-- url     : https://prove2.me/theorems/f02e8f75-0b3f-506e-9a43-c5bce9ae294e
-- title:
--   Eq. (17): $\det w=(\frac18\langle\tilde w|w\rangle)^2$, and $C(|w\rangle)=0$ iff $|w\rangle$ has fermionic Slater rank one
-- statement:
--   For two fermions with a four-dimensional single-particle space: for every antisymmetric $4\times4$ coefficient matrix $w$,
--   $$\det w=\Big(\frac18\langle\tilde w|w\rangle\Big)^2,\qquad(17)$$
--   and the concurrence $C(|w\rangle)=|\langle\tilde w|w\rangle|$ of a (normalized) state $|w\rangle$ vanishes if and only if $|w\rangle$ has fermionic Slater rank one.
--
--   Differences from the source:
--   - generalization: det w = ((1/8)⟨w̃|w⟩)² observed for the coefficient matrix of a state |w⟩ → for every antisymmetric 4×4 w; reason: the identity is homogeneous of degree 4 in w and the page calls it a special case of the matrix identity (18); normalized w are an instance
--   - encoding: A(ℂ⁴⊗ℂ⁴), its states and D = −U_ph K → 6×6 matrices in the orthonormal basis f†ᵢf†ⱼ|0⟩ (i < j, lexicographic); D = fermDualMat·K computed from the dual (15); reason: coordinates in a fixed orthonormal basis; the dual (15) is the paper's definition of D (p. 13)
--   - encoding: fermionic Slater rank = number of blocks of (6) → rank(w)/2; reason: (6) has rank 2r and w ↦ UwUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (17), p. 12 (PDF 12)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (17)** (arXiv:quant-ph/0203060v1, p. 12). For every antisymmetric `4 × 4` matrix `w`,
`det w = ((1/8)⟨w̃|w⟩)²`; and the concurrence `C(|w⟩) = |⟨w̃|w⟩|` of a two-fermion state with a
four-dimensional single-particle space vanishes if and only if `|w⟩` has fermionic Slater rank
one. -/
theorem eq_17_fermion_concurrence_zero :
    (∀ w : Matrix (Fin 4) (Fin 4) ℂ, wᵀ = -w →
      w.det = ((1 / 8 : ℂ) * dualPairing fermDualMat (fermCoord w) (fermCoord w)) ^ 2) ∧
    (∀ w : Matrix (Fin 4) (Fin 4) ℂ, IsFermState2 w →
      (fermConcurrence (fermCoord w) = 0 ↔ fermSlaterRank w = 1)) := by sorry

end IndistCorr
