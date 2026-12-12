-- Prove2me | Theorems.hex_f3.hex_f5.Thm_Fig8C_demo_chunk_6
-- name    : Fig8C.demo_chunk_6
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.841722+00:00
-- url     : https://prove2.me/theorems/f3f5ae7b-8e9c-5efb-aa6c-17a63b3b74e1
-- title:
--   Figure-eight vs demo curve: block 6
-- statement:
--   Let $X_{6}$ be the box of the figure-eight shooting certificate after $240$ integration steps (`Fig8Shooting_Data`), and let $A_{6}, B_{6}, C_{6}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot240+1)\alpha$, $(1599-2\cdot240)\alpha$, $(1601+2\cdot240)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{6}, A_{6}, B_{6}, C_{6}; 40) = \mathrm{some}\,(X_{7}, A_{7}, B_{7}, C_{7}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_6 : runD hd 40 X6 DA6 DB6 DC6 = some (X7, DA7, DB7, DC7) := by sorry
