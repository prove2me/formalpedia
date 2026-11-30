-- Prove2me | Definitions.hex_3f.hex_fe.Def_Mpfx
-- name    : Mpfx
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T06:55:25.043182+00:00
-- url     : https://prove2.me/theorems/3ffe4627-02f4-41ff-95f0-7e3d1e7bde6f
-- title:
--   Mpfx
-- statement:
--   Definitions and structural lemmas for Mpfx, from Brett Saiki and contributors's pinned Correct double rounding and FPy analyses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx.lean

import Definitions.hex_41.hex_4b.Def_Mpfx_DoubleRounding_Add
import Definitions.hex_ac.hex_5b.Def_Mpfx_DoubleRounding_Basic
import Definitions.hex_97.hex_15.Def_Mpfx_DoubleRounding_Counterexample
import Definitions.hex_e9.hex_e0.Def_Mpfx_DoubleRounding_Counterexample_Basic
import Definitions.hex_df.hex_92.Def_Mpfx_DoubleRounding_Div
import Definitions.hex_ec.hex_da.Def_Mpfx_DoubleRounding_Mul
import Definitions.hex_0c.hex_72.Def_Mpfx_DoubleRounding_Nearest
import Definitions.hex_23.hex_43.Def_Mpfx_DoubleRounding_NearestMidpoint
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Definitions.hex_9c.hex_b7.Def_Mpfx_DoubleRounding_Sqrt
import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Definitions.hex_f7.hex_7a.Def_Mpfx_Dyadic
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_a5.hex_50.Def_Mpfx_Format_Containment
import Definitions.hex_fe.hex_e7.Def_Mpfx_Format_Defs
import Definitions.hex_60.hex_20.Def_Mpfx_Format_Discrete
import Definitions.hex_25.hex_b4.Def_Mpfx_Format_Inference
import Definitions.hex_6b.hex_90.Def_Mpfx_Format_Next
import Definitions.hex_3c.hex_25.Def_Mpfx_Format_Parity
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
import Definitions.hex_87.hex_8a.Def_Mpfx_Rounding_Defs
import Definitions.hex_e3.hex_4e.Def_Mpfx_Rounding_Monotone
import Definitions.hex_62.hex_bf.Def_Mpfx_Rounding_Op
import Definitions.hex_e0.hex_a5.Def_Mpfx_Rounding_Op_Defs
import Definitions.hex_51.hex_d0.Def_Mpfx_Rounding_Op_Directed
import Definitions.hex_a2.hex_b0.Def_Mpfx_Rounding_Op_Nearest
import Definitions.hex_87.hex_6e.Def_Mpfx_Rounding_Op_ToOdd
import Definitions.hex_de.hex_37.Def_Mpfx_Rounding_Parity
import Definitions.hex_1c.hex_57.Def_Mpfx_Rounding_Restrict
import Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
import Definitions.hex_c6.hex_71.Def_Mpfx_Rounding_Ulp
import Definitions.hex_39.hex_e3.Def_Mpfx_Utils
set_option autoImplicit true


