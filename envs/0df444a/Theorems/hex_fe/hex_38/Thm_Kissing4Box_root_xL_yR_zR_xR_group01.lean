-- Prove2me | Theorems.hex_fe.hex_38.Thm_Kissing4Box_root_xL_yR_zR_xR_group01
-- name    : Kissing4Box_root_xL_yR_zR_xR.group01
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:26:25.318777+00:00
-- url     : https://prove2.me/theorems/fe386bfe-5a32-5d45-8f72-be3bdd4ec709
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 1
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 1. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem Kissing4Box_root_xL_yR_zR_xR.group01 :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 = poly_root0) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 = gram_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .y).1 = poly_root0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).1 t_root0s0s0 = true) := by sorry
