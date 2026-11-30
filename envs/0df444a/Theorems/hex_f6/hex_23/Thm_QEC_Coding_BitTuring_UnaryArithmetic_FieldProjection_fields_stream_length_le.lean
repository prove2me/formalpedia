-- Prove2me | Theorems.hex_f6.hex_23.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_fields_stream_length_le
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.FieldProjection.fields_stream_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T08:07:55.489239+00:00
-- url     : https://prove2.me/theorems/f62325b8-c855-47a9-93f4-269629507d27
-- title:
--   Field Projection: fields stream length le
-- statement:
--   Proved actual execution phase or mathematical tape invariant for the complete program.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFieldProjection.lean#L337-L341
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFieldProjection.lean#L337-L341

import Definitions.hex_fb.hex_2a.Def_QEC_Coding_BitTuring_UnaryOutputEquality
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FieldProjection
variable (n:ℕ) (keep:Fin (n+1)→Bool)

theorem QEC.Coding.BitTuring.UnaryArithmetic.FieldProjection.fields_stream_length_le (i:ℕ) (xs:List ℕ) :
    (stream (fields n keep i xs)).length≤(stream xs).length := by sorry
