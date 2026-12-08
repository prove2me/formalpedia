-- Prove2me | Theorems.hex_dc.hex_bf.Thm_GenEntropies_proposition_3_5
-- name    : GenEntropies.proposition_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.619723+00:00
-- url     : https://prove2.me/theorems/dcbf03cc-3287-5695-99f6-fa5d1958c371
-- title:
--   Proposition 3.5 (bounds): $-\log|A|\le H^\epsilon_H(A|B)\le\log|A|$; $0\le H^\epsilon_H(X|B)\le\log|X|$ for CQ states, with the two extremal cases
-- statement:
--   Let $0<\varepsilon\le1$. (i) For every state $\rho_{AB}$: $-\log|A|\le H^\varepsilon_H(A|B)_\rho\le\log|A|$ (30). (ii) For every classical-quantum state $\rho_{XB}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_B$: $0\le H^\varepsilon_H(X|B)_\rho\le\log|X|$ (31). (iii) If $\operatorname{Tr}(\rho^x_B\rho^{x'}_B)=0$ for all $x'\ne x$, then $H^\varepsilon_H(X|B)_\rho=0$. (iv) For $\rho_{XB}=\frac1{|X|}1_X\otimes\rho_B$ ($X$ nonempty, $\rho_B$ a state), $H^\varepsilon_H(X|B)_\rho=\log|X|$.
--
--   Differences from the source:
--   - reading: ε unstated → 0 < ε ≤ 1; reason: the standing range
--   - reading: the entropy is maximal → H^ε_H(X|B) = log|X|, the upper bound of (31); reason: "maximal" refers to the bound just proved
--   - encoding: an orthonormal basis {|x⟩} of H_X → the standard basis of ℂ^X; reason: a unitary relabeling of H_X; H^ε_H is invariant under local unitaries on X
--   - encoding: ρ_XB = (1/|X|) I_X ⊗ ρ_B a state → Nonempty X; reason: only excludes the empty system, where (1/|X|) I_X is not a state
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.5, p. 10

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.5 (Bounds), arXiv:1211.3141v2, p. 10, Eqs. (30)-(31). For `0 < ε ≤ 1`:
(i) `−log|A| ≤ H^ε_H(A|B)_ρ ≤ log|A|` for every state `ρ_AB`;
(ii) `0 ≤ H^ε_H(X|B)_ρ ≤ log|X|` for every classical-quantum state `ρ_XB = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_B`;
(iii) `H^ε_H(X|B)_ρ = 0` if `Tr(ρ^x_B ρ^{x'}_B) = 0` for all `x' ≠ x`;
(iv) `H^ε_H(X|B)_ρ = log|X|` for `ρ_XB = (1/|X|) 1_X ⊗ ρ_B`. -/
theorem proposition_3_5 {a b X : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype X] [DecidableEq X] (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ ρ : Matrix (a × b) (a × b) ℂ, IsState ρ →
        ((-Real.logb 2 (Fintype.card a) : ℝ) : EReal) ≤ HH ε ρ ∧
          HH ε ρ ≤ ((Real.logb 2 (Fintype.card a) : ℝ) : EReal)) ∧
      (∀ (p : X → ℝ) (ρx : X → Matrix b b ℂ), IsProbDist p → (∀ x, IsState (ρx x)) →
        (0 ≤ HH ε (cqState p ρx) ∧
            HH ε (cqState p ρx) ≤ ((Real.logb 2 (Fintype.card X) : ℝ) : EReal)) ∧
          ((∀ x x', x ≠ x' → (ρx x * ρx x').trace = 0) → HH ε (cqState p ρx) = 0)) ∧
      (∀ ρB : Matrix b b ℂ, IsState ρB → Nonempty X →
        HH ε (((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)) ⊗ₖ ρB) =
          ((Real.logb 2 (Fintype.card X) : ℝ) : EReal)) := by sorry

end GenEntropies
