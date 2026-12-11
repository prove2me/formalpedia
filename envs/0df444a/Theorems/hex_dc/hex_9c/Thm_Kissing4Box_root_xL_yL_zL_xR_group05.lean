-- Prove2me | Theorems.hex_dc.hex_9c.Thm_Kissing4Box_root_xL_yL_zL_xR_group05
-- name    : Kissing4Box_root_xL_yL_zL_xR.group05
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:27.586057+00:00
-- url     : https://prove2.me/theorems/dc9cf2ba-ddc1-56b9-b140-6fca73e8f559
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 5
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 5. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xR.group05 :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s0s1 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).1 .y).2 .z).2 t_root1s1s0s1s1 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1 .x).2 = poly_root1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1 .x).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).2 .x).1 t_root1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1 .x).2 = poly_root1s1s1s1) := by sorry
