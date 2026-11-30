-- Prove2me | Theorems.hex_f7.hex_5a.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_2_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:47:18.415999+00:00
-- url     : https://prove2.me/theorems/f75a6567-37e6-4aee-abcb-a2d276ef9368
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 2 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 2 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L40-L42
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L40-L42

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_9 :
    sourceTripleCoefficient 1 2 9 = cubicGateCoefficient 1 2 9 := by sorry
