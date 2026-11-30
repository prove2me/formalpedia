-- Prove2me | Theorems.hex_df.hex_7f.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_2_6
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:47:09.591609+00:00
-- url     : https://prove2.me/theorems/df7fc23f-79b5-43db-95fd-24ac66c74c7c
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 2 6
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 2 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L25-L27
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L25-L27

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_6 :
    sourceTripleCoefficient 1 2 6 = cubicGateCoefficient 1 2 6 := by sorry
