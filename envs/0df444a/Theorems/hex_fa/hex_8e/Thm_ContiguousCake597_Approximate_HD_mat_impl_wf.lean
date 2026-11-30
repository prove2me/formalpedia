-- Prove2me | Theorems.hex_fa.hex_8e.Thm_ContiguousCake597_Approximate_HD_mat_impl_wf
-- name    : ContiguousCake597.Approximate.HD.mat_impl_wf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:30:20.370152+00:00
-- url     : https://prove2.me/theorems/fa8ebda8-1e23-5954-8fc9-e1f265dc7132
-- title:
--   Polynomial-time threshold instance from a well-formed labelling circuit
-- statement:
--   There is a polynomial-time map that, on input the code of a well-formed circuit $C_1$ followed by the code of any circuit $C_2$, outputs the binary code of the $0/1$ adjacency matrix of the threshold graph compiled from the DFHM network of $C_1$, with $N=\lfloor C_1.n/8\rfloor$ and $M=8$.
--
--   The well-formedness hypothesis cannot be dropped. Without it, the number of inputs $C_1.n$ is written in binary and can be exponential in the code length, while the matrix has at least $(C_1.n)^2$ entries. This is the corrected version of `HD.mat_impl`.
-- source:
--   Glue of the reduction End-of-Line ≤ threshold games (DFHM arXiv:2209.15149 §3.2, Theorem 4.23), cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue

namespace ContiguousCake597.Approximate.HD

theorem mat_impl_wf : ∃ fM : List Bool → List Bool, CookPvsNP.PolyTimeComputable fM ∧
    ∀ C1 C2 : ConstrSOSP.Circuit, C1.WF →
      fM (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2) =
        CardinalMatching.encRatMatrix (kcompile (pcNet C1 (C1.n / 8) 8)).n
          (thrMat (kcompile (pcNet C1 (C1.n / 8) 8))) := by sorry

end ContiguousCake597.Approximate.HD
