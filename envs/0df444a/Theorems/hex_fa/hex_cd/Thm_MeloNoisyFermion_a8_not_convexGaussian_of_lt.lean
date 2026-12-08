-- Prove2me | Theorems.hex_fa.hex_cd.Thm_MeloNoisyFermion_a8_not_convexGaussian_of_lt
-- name    : MeloNoisyFermion.a8_not_convexGaussian_of_lt
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:45.673952+00:00
-- url     : https://prove2.me/theorems/facdbb31-1355-5ff9-9397-844af376b96b
-- title:
--   $\varrho_{a_8}(p)$ is not convex-Gaussian for $p\in[0,8/15)$ (p. 13)
-- statement:
--   For every $p$ with $0\le p<8/15$, the state $\varrho_{a_8}(p)=(1-p)|a_8\rangle\langle a_8|+p\,I/16$ is not convex-Gaussian: it is not a finite convex combination of pure Gaussian states.
--
--   Differences from the source:
--   - reading: "for p < 8/15" for the state ϱ_a8(p) of Eq. (21), defined for 0 ≤ p ≤ 1 → 0 ≤ p < 8/15; reason: Eq. (21) restricts p to [0, 1]
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, ϱ_a8(p) is not convex-Gaussian for p < 8/15 (p. 13), p. 13

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Goal** (arXiv:1208.5334v3, p. 13): for every `p ∈ [0, 8/15)` the state `ρ_a8(p)` is not
convex-Gaussian. -/
theorem a8_not_convexGaussian_of_lt (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 8 / 15) :
    ¬ IsConvexGaussian (rhoA8 p) := by sorry

end MeloNoisyFermion
