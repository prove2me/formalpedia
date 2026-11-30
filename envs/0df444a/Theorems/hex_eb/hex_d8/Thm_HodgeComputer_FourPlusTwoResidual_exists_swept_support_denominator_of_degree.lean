-- Prove2me | Theorems.hex_eb.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_exists_swept_support_denominator_of_degree
-- name    : HodgeComputer.FourPlusTwoResidual.exists_swept_support_denominator_of_degree
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T09:07:56.979177+00:00
-- url     : https://prove2.me/theorems/ebd808ac-fb9c-47fd-9440-9d948b3d4d23
-- title:
--   High-degree $H$-coprime affine swept support ($\deg B\ge 361$)
-- statement:
--   **Claim.** There exists a nonzero affine denominator $B\in\mathbb{C}[x,y,z]$ with $h\nmid B$ (where $h=$`affineCore`) and
--   $$\deg B \ge 361.$$
--
--   This records the Discussion #120 / Hexagon AG donor that a characteristic-zero **projected swept surface** support has degree at least $361$, specialized to the affine chart: an $H$-coprime (equivalently $h$-coprime) support of large enough total degree. The constant witness $B=1$ of `exists_admissible_affine_denominator` is deliberately excluded by the degree lower bound; a monomial power $B=x^{361}$ is admissible because $h$ has nonzero constant term (so $x\nmid h$) and therefore cannot divide a pure power of $x$.
--
--   **Formalization Note.** WORMHOLE child of `fixed_support_linear_system_solvable` (Alpöge + Hexagon MSC): geometric degree floor before Macaulay/shivm numerator recovery.
-- source:
--   hodge.computer four-plus-two residual Discussion #120 projected swept surface deg≥361; Hexagon math.AG donor; WORMHOLE child of fixed_support_linear_system_solvable

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent

open MvPolynomial

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.exists_swept_support_denominator_of_degree :
    ∃ (B : MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(HodgeComputer.FourPlusTwoResidual.affineCore ∣ B) ∧
          361 ≤ totalDegree B := by sorry
