-- Prove2me | Theorems.hex_e4.hex_7b.Thm_KDistinctLB_corollary_3_14
-- name    : KDistinctLB.corollary_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:57.639728+00:00
-- url     : https://prove2.me/theorems/e47b1930-a6a2-5176-a6d4-52a5f55dc5e2
-- title:
--   Corollary 3.14 — every $T$-query algorithm evaluates $g$ with success probability exactly $1/2$
-- statement:
--   In the setting of Claim 3.13 ($\theta$ a dual polynomial of degree $2T$, $p_y=|\theta(y)|$, $g(y)=1$ iff $\theta(y)\ge0$), every quantum algorithm evaluating $g$ with $T$ queries has total success probability exactly
--   $$\tfrac12 .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 19, Corollary 3.14

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly

open Classical

namespace KDistinctLB

/-- **Corollary 3.14** (arXiv:2604.05133v2, p. 19). With `θ`, `p_y = |θ(y)|` and `g` as in
Section 3.6 (`θ` a dual polynomial of degree `2T`), any quantum algorithm evaluating `g` in `T`
queries has total success probability exactly `1/2`. -/
theorem corollary_3_14 {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    {W : Type*} [Fintype W] [DecidableEq W] (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ (gOf θ)).successProb A T = 1 / 2 := by sorry

end KDistinctLB
