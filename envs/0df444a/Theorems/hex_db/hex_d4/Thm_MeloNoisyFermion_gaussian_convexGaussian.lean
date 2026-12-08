-- Prove2me | Theorems.hex_db.hex_d4.Thm_MeloNoisyFermion_gaussian_convexGaussian
-- name    : MeloNoisyFermion.gaussian_convexGaussian
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:18.057476+00:00
-- url     : https://prove2.me/theorems/dbd4f435-04f8-53f1-a03c-ff36fb1f877f
-- title:
--   Every fermionic Gaussian state is a convex mixture of pure Gaussian states (pp. 4–5)
-- statement:
--   Every fermionic Gaussian state $\varrho=2^{-m}\prod_{k=1}^m(I+i\lambda_k\tilde c_{2k-1}\tilde c_{2k})$, $\tilde c=R^Tc$, $R\in SO(2m)$, $\lambda\in[-1,1]^m$, is convex-Gaussian: a finite convex combination of pure Gaussian states.
--
--   Differences from the source:
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Mixed Gaussian states are convex mixtures of pure Gaussian states (pp. 4-5), p. 4

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, pp. 4–5: every fermionic Gaussian state (standard form (4) with
`λ ∈ [−1, 1]^m`) is a convex mixture of pure Gaussian states. -/
theorem gaussian_convexGaussian {m : ℕ} (ρ : Op m) (hρ : IsGaussian ρ) : IsConvexGaussian ρ := by sorry

end MeloNoisyFermion
