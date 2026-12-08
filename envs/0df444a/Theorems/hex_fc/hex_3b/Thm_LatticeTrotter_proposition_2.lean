-- Prove2me | Theorems.hex_fc.hex_3b.Thm_LatticeTrotter_proposition_2
-- name    : LatticeTrotter.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:19.005795+00:00
-- url     : https://prove2.me/theorems/fc3b8b49-8430-5749-a22c-9b22b290018f
-- title:
--   Proposition 2 (corrected: $\mathrm{ad}^{\delta_m}$ and $v_{m1}+\dots+v_{m\gamma_m}$ in the last block): differentiation rule for the adjoint representation (42)
-- statement:
--   Let $X_{ij}$ ($1\le i\le m$, $1\le j\le\gamma_i$), $Y_{ij}$ ($1\le j\le\delta_i$) and $Z$ be operators, and let $F(\tau_1,\dots,\tau_m)$ be the operator (42),
--   $\mathrm{Ad}_{e^{\tau_1X_{11}}}\cdots\mathrm{Ad}_{e^{\tau_1X_{1\gamma_1}}}\mathrm{ad}_{Y_{11}}\cdots\mathrm{ad}_{Y_{1\delta_1}}\cdots\mathrm{Ad}_{e^{\tau_mX_{m1}}}\cdots\mathrm{Ad}_{e^{\tau_mX_{m\gamma_m}}}\mathrm{ad}_{Y_{m1}}\cdots\mathrm{ad}_{Y_{m\delta_m}}(Z)$
--   (abbreviated $\mathrm{Ad}^{\gamma_1}_{\tau_1}\mathrm{ad}^{\delta_1}\cdots\mathrm{Ad}^{\gamma_m}_{\tau_m}\mathrm{ad}^{\delta_m}(Z)$ in (43)). Then for all $w\in\mathbb N^m$ and $\tau\in\mathbb R^m$
--   $$\frac{\partial^{w_1+\dots+w_m}}{\partial\tau_1^{w_1}\cdots\partial\tau_m^{w_m}}F(\tau)=\sum_{v_{11}+\dots+v_{1\gamma_1}=w_1}\cdots\sum_{v_{m1}+\dots+v_{m\gamma_m}=w_m}\prod_{i=1}^m\binom{w_i}{v_{i1}\cdots v_{i\gamma_i}}\,(\mathrm{Ad}_{e^{\tau_1X_{11}}}\mathrm{ad}^{v_{11}}_{X_{11}})\cdots(\mathrm{Ad}_{e^{\tau_1X_{1\gamma_1}}}\mathrm{ad}^{v_{1\gamma_1}}_{X_{1\gamma_1}})\mathrm{ad}_{Y_{11}}\cdots\mathrm{ad}_{Y_{1\delta_1}}\cdots(\mathrm{Ad}_{e^{\tau_mX_{m1}}}\mathrm{ad}^{v_{m1}}_{X_{m1}})\cdots(\mathrm{Ad}_{e^{\tau_mX_{m\gamma_m}}}\mathrm{ad}^{v_{m\gamma_m}}_{X_{m\gamma_m}})\mathrm{ad}_{Y_{m1}}\cdots\mathrm{ad}_{Y_{m\delta_m}}(Z),$$
--   each $\mathrm{Ad}_{\tau_i}\mathrm{ad}^{v}$ pairing $\mathrm{Ad}_{e^{\tau_iX_{ij}}}$ with $\mathrm{ad}_{X_{ij}}$ of the same $X_{ij}$.
--
--   Differences from the source:
--   - correction: last block of (44): ad^{δ_ℓ} on the left side and the index range v_{m1}+⋯+v_{mγ_1} = w_m → ad^{δ_m} and v_{m1}+⋯+v_{mγ_m} = w_m; reason: index typos: ℓ is never defined and the m-th block has γ_m factors, as in the first sum of (44), in (42)-(43) and in (45) (PDF 14); no excluded cases
--   - reading: the abbreviated notation (43), which omits the operators X_{ij}, Y_{ij}; row 2 of (42) prints the time variable τ₁ → explicit operators X_{ij}, Y_{ij}, Z (adjRep), block i using τ_i, and Ad_{τ_i}ad^{v_{ij}} read as Ad_{e^{τ_iX_{ij}}} ad_{X_{ij}}^{v_{ij}}; reason: (43) says the abbreviation keeps only τ_1, …, τ_m, block i of (43) has time variable τ_i, and Proposition 1 differentiates Ad_{e^{tX}} into Ad_{e^{tX}} ad_X
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
--   - encoding: mixed partial ∂^{w₁+⋯+w_m}/∂τ₁^{w₁}⋯∂τ_m^{w_m}; multinomial coefficient (w_i; v_{i1}, …, v_{iγ_i}); sums over compositions → mixedPartial (iterated one-variable derivatives, τ_m innermost); Nat.multinomial; Finset.Nat.antidiagonalTuple and Fintype.piFinset; reason: F is smooth, so the order of the partial derivatives is immaterial; the finsets enumerate exactly the compositions of w_i into γ_i parts
-- source:
--   arXiv:1901.00564v2, Proposition 2, Supplementary Material p. S7 (PDF 14)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Proposition 2 (differentiation rule for the abbreviated adjoint representation;
arXiv:1901.00564v2, Supplementary Material p. S7, PDF 14), Eq. (44), stated for the
unabbreviated operator (42) and with the index typos of the last block corrected
(`ad^{δ_ℓ}` → `ad^{δ_m}`, `v_{m1} + ⋯ + v_{mγ_1}` → `v_{m1} + ⋯ + v_{mγ_m}`):
`∂^{w₁+⋯+w_m}/∂τ₁^{w₁}⋯∂τ_m^{w_m} F(τ) = Σ_{v₁: Σ_j v_{1j} = w₁} ⋯ Σ_{v_m: Σ_j v_{mj} = w_m}
  Π_i (w_i; v_{i1}, …, v_{iγ_i}) · (Ad_{e^{τ₁X₁₁}} ad_{X₁₁}^{v₁₁}) ⋯ (Ad_{e^{τ₁X_{1γ₁}}} ad_{X_{1γ₁}}^{v_{1γ₁}})
  ad_{Y₁₁} ⋯ ad_{Y_{1δ₁}} ⋯ (Ad_{e^{τ_mX_{m1}}} ad^{v_{m1}}) ⋯ (Ad_{e^{τ_mX_{mγ_m}}} ad^{v_{mγ_m}})
  ad_{Y_{m1}} ⋯ ad_{Y_{mδ_m}} (Z)`. -/
theorem proposition_2 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (γ δ : Fin m → ℕ)
    (X : (i : Fin m) → Fin (γ i) → Matrix ι ι ℂ) (Y : (i : Fin m) → Fin (δ i) → Matrix ι ι ℂ)
    (Z : Matrix ι ι ℂ) (w : Fin m → ℕ) (τ : Fin m → ℝ) :
    mixedPartial (adjRep γ δ X Y Z) w τ =
      ∑ v ∈ Fintype.piFinset (fun i : Fin m => Finset.Nat.antidiagonalTuple (γ i) (w i)),
        (∏ i : Fin m, ((Nat.multinomial Finset.univ (v i) : ℕ) : ℂ)) •
          compList (List.ofFn fun i : Fin m =>
            compList (List.ofFn fun j : Fin (γ i) => AdExp (X i j) (τ i) ∘ (ad (X i j))^[v i j]) ∘
              compList (List.ofFn fun j : Fin (δ i) => ad (Y i j))) Z := by sorry

end LatticeTrotter
