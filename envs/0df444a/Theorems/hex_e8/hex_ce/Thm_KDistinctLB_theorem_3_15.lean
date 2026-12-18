-- Prove2me | Theorems.hex_e8.hex_ce.Thm_KDistinctLB_theorem_3_15
-- name    : KDistinctLB.theorem_3_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:57.184642+00:00
-- url     : https://prove2.me/theorems/e8ce301f-bd20-5335-a6cf-cc54faf19e79
-- title:
--   Theorem 3.15 — a dual polynomial of degree $2T$ with correlation $\varepsilon$ bounds the success probability on $f$ by $1-\varepsilon$
-- statement:
--   Let $q=2$, $f:\{0,1\}^n\to\{0,1\}$ a total Boolean function, $\theta$ a dual polynomial of degree $2T$ and $\varepsilon=\sum_x\theta(x)f(x)$ (Eq. (3.34)). Every quantum algorithm evaluating $f$ with $T$ queries has, under $p_y=|\theta(y)|$, success probability at most
--   $$1-\varepsilon .$$
--
--   **Formalization Note** $f$ takes values in `ZMod 2` and enters $\varepsilon$ through its representative in $\{0,1\}$.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 19, Theorem 3.15

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly

open Classical

namespace KDistinctLB

/-- **Theorem 3.15** (arXiv:2604.05133v2, p. 19). Let `θ` be a dual polynomial of degree `2T`,
`p_y = |θ(y)|`, `f : {0,1}^n → {0,1}` total and `ε = Σ_x θ(x) f(x)` (Eq. (3.34)). Any quantum
algorithm evaluating `f` and making `T` queries has success probability at most `1 − ε`. -/
theorem theorem_3_15 {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    (f : Inp n 2 → ZMod 2) {W : Type*} [Fintype W] [DecidableEq W]
    (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ f).successProb A T ≤ 1 - ∑ x, θ x * ((f x).val : ℝ) := by sorry

end KDistinctLB
