-- Prove2me | Theorems.hex_f5.hex_8d.Thm_GongMSD_corollary_5_5
-- name    : GongMSD.corollary_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:12.712549+00:00
-- url     : https://prove2.me/theorems/f58de530-6a75-5c47-889d-214c0d6f7e30
-- title:
--   Corollary 5.5 — punctured one-point CSS codes $[[n-z-k,k,(d_X,d_Z)]]_q$ with $d_X\ge n-z-r-k$, $d_Z\ge r-2g+2-k$
-- statement:
--   With $\chi,D,Q$ as in Lemma 5.4, suppose $C=C_L(D,rQ)$ is $\Lambda_\Gamma$-triorthogonal ($\lambda=x^{e_0}y^{e_1}z^{e_2}$, $e_j$ powers of $p$), $2g-2<r<n$, $z$ the number of zero entries of $\Gamma$, $k\le r-g+1$ and $z+k<n-r$. Then one can choose $k$ coordinates $I$ with $\Gamma_i\ne0$ such that, deleting the $z$ zero coordinates of $\Gamma$ and puncturing $C$ on $I$ (Prop. 5.2), the CSS code with X-logical space $C|_J$ and X-stabilizer space $\{c\in C:c|_I=0\}|_J$ ($J$ the remaining coordinates) has $n-z-k$ physical and $k$ logical qudits, the restricted form satisfies $\Lambda_{\Gamma|_J}(x|_J,y|_J,w|_J)=-\sum_{a}\Gamma_{i_a}\lambda(x_{i_a},y_{i_a},w_{i_a})$ for $x,y,w\in C$ (Eq. (110) for the punctured basis), and $d_X\ge n-z-r-k$, $d_Z\ge r-2g+2-k$.
--
--   Differences from the source:
--   - reading: "one can delete … and choose k remaining coordinates to puncture so as to obtain" → existence of $I$; reason: as printed
--   - encoding: Eq. (110) for the punctured generator matrix → its basis-free form for all codewords; reason: equivalent: (110) is this identity on a systematic basis
--   - encoding: the curve → function field with full constant field (published RiemannRoch chain); reason: as in Lemma 5.4
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Corollary 5.5, p. 45

import Mathlib
import Definitions.hex_bf.hex_5c.Def_GongMSD_AGCodes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open scoped Polynomial RatFunc
open FunctionField.Chart


open Classical in
/-- **Corollary 5.5** (punctured one-point CSS code parameters; arXiv:2608.09727v1, p. 45). With `χ`,
`D`, `Q` as in Lemma 5.4, let `C = C_L(D, rQ)` be `Λ_Γ`-triorthogonal (`λ = x^{e₀}y^{e₁}z^{e₂}`, `e_j`
powers of `p`), `2g - 2 < r < n`, `z = #{i : Γ_i = 0}`, `k ≤ r - g + 1`, `z + k < n - r`. Then one can
choose `k` coordinates `I` with `Γ_i ≠ 0` such that, deleting the zero coordinates of `Γ` and
puncturing `C` on `I`, the CSS code (X logical space `C|_J`, X stabilizers `{c ∈ C : c|_I = 0}|_J`)
has `n - z - k` physical and `k` logical qudits, the restricted form obeys Eq. (110), and
`d_X ≥ n - z - r - k`, `d_Z ≥ r - 2g + 2 - k`. -/
theorem corollary_5_5 (k K : Type*) [Field k] [Fintype k] [DecidableEq k] [Field K] [Algebra k K] [Algebra k[X] K]
    [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K] (p : ℕ) [CharP k p] {n : ℕ}
    (P : Fin n → PlaceA k K) (hP : Function.Injective P) (hPr : ∀ i, IsRationalPlace k K (P i))
    (Q : PlaceA k K) (hQ : IsRationalPlace k K Q) (hQD : ∀ i, P i ≠ Q) (r : ℕ)
    (hr₁ : (2 * genus k K : ℤ) - 2 < r) (hr₂ : r < n) (Γ : Fin n → k) (e : Fin 3 → ℕ)
    (he : ∀ j, ∃ t : ℕ, e j = p ^ t)
    (hC : IsLambdaOrth e Γ (agCode k K P (onePointDivisor k K Q r))) (kk : ℕ)
    (hk₁ : (kk : ℤ) ≤ r - genus k K + 1)
    (hk₂ : (Finset.univ.filter fun i => Γ i = 0).card + kk < n - r) :
    let C := agCode k K P (onePointDivisor k K Q r)
    let z := (Finset.univ.filter fun i => Γ i = 0).card
    ∃ I : Fin kk → Fin n, Function.Injective I ∧ (∀ a, Γ (I a) ≠ 0) ∧
      let J := {j : Fin n // Γ j ≠ 0 ∧ j ∉ Set.range I}
      let res : (Fin n → k) →ₗ[k] (J → k) := LinearMap.funLeft k k (fun j : J => j.1)
      let Lsp := C.map res
      let Ssp := (C ⊓ {c | ∀ a, c (I a) = 0} : Set (Fin n → k)) |> Submodule.span k |>.map res
      Fintype.card J = n - z - kk ∧
      Module.finrank k Lsp = Module.finrank k Ssp + kk ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ w ∈ C, lambdaForm e (fun j : J => Γ j.1) (res x) (res y) (res w) =
        -∑ a, Γ (I a) * x (I a) ^ e 0 * y (I a) ^ e 1 * w (I a) ^ e 2) ∧
      ((n - z - r - kk : ℕ) : ℕ∞) ≤ xDistanceOf Lsp Ssp ∧
      (((r : ℤ) - 2 * genus k K + 2 - kk).toNat : ℕ∞) ≤ zDistanceOf Lsp Ssp := by sorry

end GongMSD
