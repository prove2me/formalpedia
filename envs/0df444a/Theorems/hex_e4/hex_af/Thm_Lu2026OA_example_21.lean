-- Prove2me | Theorems.hex_e4.hex_af.Thm_Lu2026OA_example_21
-- name    : Lu2026OA.example_21
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:57.307237+00:00
-- url     : https://prove2.me/theorems/e4af70db-963e-5341-a7cb-9affd1753d69
-- title:
--   Example 3.5: the displayed matrix for v = 21
-- statement:
--   The 4 x 21 matrix of Example 3.5 over Z_21 is a difference matrix and the displayed fifth row is an adder for it.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Example 3.5

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem example_21 :
    IsDiffMatrix 4 (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21)) ∧
    IsAdder (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21))
      (fun j => ((![16, 4, 10, 11, 17, 5, 18, 6, 12, 9, 15, 3, 7, 2, 1, 20, 19, 14, 13, 0, 8] j : ℕ) :
        ZMod 21)) := by
  sorry

end Lu2026OA
