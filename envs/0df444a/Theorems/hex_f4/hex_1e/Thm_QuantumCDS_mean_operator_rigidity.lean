-- Prove2me | Theorems.hex_f4.hex_1e.Thm_QuantumCDS_mean_operator_rigidity
-- name    : QuantumCDS.mean_operator_rigidity
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:13.231841+00:00
-- url     : https://prove2.me/theorems/f41e36fd-1d5f-503b-8443-4a2fbf37c5d0
-- title:
--   Approximating the Walsh sign times the identity requires exponential rank in $\sqrt n$
-- statement:
--   There are absolute constants $c,\delta>0$ with the following property. Let $n,r$ be nonnegative integers and $A,B$ nonzero finite-dimensional complex Hilbert spaces. Write $D=\dim A\dim B$. Suppose a matrix table on independent uniform $n$-bit strings admits the decomposition
--
--   $$
--   M_{xy}=\sum_{t=1}^r U_t(x)\otimes V_t(y)
--   $$
--
--   with arbitrary square matrices on the respective spaces. If the singular values $\sigma_j$ satisfy
--
--   $$
--   \mathbb E_{x,y}\frac{1}{D}\sum_{j=1}^D
--   \sqrt{\sigma_j\bigl(M_{xy}-(-1)^{x\cdot y}I_D\bigr)}
--   \le\delta,
--   $$
--
--   then
--
--   $$
--   \log_2(1+r)\ge c\sqrt n.
--   $$
--
--   The dot product is over the binary field. The same constants work for all local dimensions.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Quantum/Rigidity.lean#L254-L279

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

open QuantumCDS
open Real Matrix Finset

theorem QuantumCDS.mean_operator_rigidity :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (n r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
        mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ δ →
        c * Real.sqrt n ≤ Real.logb 2 (1 + (r : ℝ)) := by sorry
