-- Prove2me | Theorems.hex_ec.hex_2f.Thm_RomanivSagan2026_a3_witness
-- name    : RomanivSagan2026.a3_witness
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:51:38.330277+00:00
-- url     : https://prove2.me/theorems/ec2f5640-83d2-5eef-ae0c-7f62a7f641bf
-- title:
--   Proposition 2(3): the witness A_3 = U_1 + U_1^2
-- statement:
--   $A_3=\left(\begin{smallmatrix}0&1&1\\1&-2&-1\\1&1&-2\end{smallmatrix}\right)=U_1+U_1^2$ for the companion matrix $U_1$ of $t^3+2t-1$, $A_3$ is strongly 2-good in $M_3(\mathbb Z)$, and $\det A_3=\det(I_3-A_3)=4$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 3, Proposition 2(3) (witness part)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem a3_witness :
    !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2] =
      !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] + !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] ^ 2 ∧
    IsStrongly2Good !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2] ∧
    (!![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2]).det = 4 ∧
    (1 - !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2]).det = 4 := by sorry

end RomanivSagan2026
