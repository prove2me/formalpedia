-- Prove2me | Theorems.hex_fa.hex_63.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_7_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_7_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:03:46.628395+00:00
-- url     : https://prove2.me/theorems/fa636f6b-9142-4f2f-93b0-45edf21c7214
-- title:
--   Why24 Appendix ANF: source Coefficient triple 3 7 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 3 7 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part13.lean#L53-L55
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part13.lean#L53-L55

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_7_9 :
    sourceTripleCoefficient 3 7 9 = cubicGateCoefficient 3 7 9 := by sorry
