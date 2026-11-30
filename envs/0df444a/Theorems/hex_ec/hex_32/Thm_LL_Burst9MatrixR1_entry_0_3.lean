-- Prove2me | Theorems.hex_ec.hex_32.Thm_LL_Burst9MatrixR1_entry_0_3
-- name    : LL_Burst9MatrixR1.entry_0_3
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-21T04:28:16.281628+00:00
-- url     : https://prove2.me/theorems/ec323876-f0d6-464a-bded-e8cdcd7690a7
-- title:
--   Lower bound $a_{1,4}\ge 0.0269346$ for Wu's Section 7 matrix, $s=2.2$
-- statement:
--   The integral $\int_{2.4}^{2.5}\Xi_2(t;2.2,4.54,3.53,2.90,2.44)\,dt$, which is Wu's matrix entry $a_{1,4}$ and the entry in row 0, column 3 of integralMatrix, is at least $\frac{269346}{10^7}=0.0269346$. Here $\Xi_2$ is the kernel of display 3.22 with $s=2.2$, $s'=4.54$, $\kappa_1=3.53$, $\kappa_2=2.90$, $\kappa_3=2.44$, and a numerical evaluation gives $0.0269346906$, a margin of about $9.1\times 10^{-8}$.
-- source:
--   J. Wu, Chen's double sieve, Goldbach's conjecture and the twin prime problem, Acta Arith. 114, 2004, 215-273, arXiv 0705.1652, display 7.1 on page 30 with the kernel of display 3.22, page 15

import Mathlib
import Definitions.hex_d7.hex_31.Def_LL_Burst9MatrixR1_Params
import Definitions.hex_5d.hex_8f.Def_LL_Burst9MatrixR1_alpha
import Definitions.hex_63.hex_6a.Def_LL_Burst9MatrixR1_ind
import Definitions.hex_c6.hex_4a.Def_LL_Burst9MatrixR1_sigma
import Definitions.hex_6f.hex_68.Def_LL_Burst9MatrixR1_sigma0
import Definitions.hex_a3.hex_58.Def_LL_Burst9MatrixR1_Xi1
import Definitions.hex_0b.hex_6d.Def_LL_Burst9MatrixR1_Xi2
import Definitions.hex_dc.hex_46.Def_LL_Burst9MatrixR1_tableParams
import Definitions.hex_17.hex_60.Def_LL_Burst9MatrixR1_grid
import Definitions.hex_6b.hex_42.Def_LL_Burst9MatrixR1_tableSp
import Definitions.hex_5b.hex_a2.Def_LL_Burst9MatrixR1_candidateMatrixQ
import Definitions.hex_87.hex_c2.Def_LL_Burst9MatrixR1_tableKernel
import Definitions.hex_38.hex_aa.Def_LL_Burst9MatrixR1_integralMatrix

open Real Set intervalIntegral Filter MeasureTheory
open scoped Topology

namespace LL_Burst9MatrixR1
theorem entry_0_3 : (candidateMatrixQ 0 3 : ℝ) ≤ integralMatrix 0 3 := by sorry
end LL_Burst9MatrixR1
