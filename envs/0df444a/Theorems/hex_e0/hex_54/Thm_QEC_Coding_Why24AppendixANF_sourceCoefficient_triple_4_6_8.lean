-- Prove2me | Theorems.hex_e0.hex_54.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_4_6_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_4_6_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:08:46.600874+00:00
-- url     : https://prove2.me/theorems/e054da22-9867-4881-9a05-33a49ffd939d
-- title:
--   Why24 Appendix ANF: source Coefficient triple 4 6 8
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 4 6 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part14.lean#L57-L59
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part14.lean#L57-L59

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_4_6_8 :
    sourceTripleCoefficient 4 6 8 = cubicGateCoefficient 4 6 8 := by sorry
