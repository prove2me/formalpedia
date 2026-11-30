-- Prove2me | Theorems.hex_e8.hex_62.Thm_ContiguousCake597_Approximate_HD_plSS_boundary
-- name    : ContiguousCake597.Approximate.HD.plSS_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:07:30.56229+00:00
-- url     : https://prove2.me/theorems/e8620f46-a0e6-53a5-9861-f34d20fb30db
-- title:
--   The PL refinement satisfies the StrongSperner boundary conditions
-- statement:
--   Let $C$ be a 3D colouring that satisfies the Sperner boundary rule. Then its integer piecewise-linear refinement with factor $64$ is a StrongSperner instance: every side is at least $2$, the label is $+1$ in coordinate $i$ on the face $x_i=1$, and it is $-1$ on the face $x_i=64L_i+1$.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.1 (StrongSperner, Theorem 3.1 cited from DSZ21; Remark 3: End-of-Line → Sperner via Chen–Deng embedding); cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_de.hex_40.Def_ContiguousCake597_Approximate_HDPL

namespace ContiguousCake597.Approximate.HD

theorem plSS_boundary (C : ColInst) (h : C.Valid) : (plSS C).Boundary := by sorry

end ContiguousCake597.Approximate.HD
