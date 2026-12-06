-- Prove2me | Theorems.hex_f9.hex_37.Thm_GlobalTheory_HCF_absDetA_mul_expCurve
-- name    : GlobalTheory.HCF.absDetA_mul_expCurve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:48:40.603484+00:00
-- url     : https://prove2.me/theorems/f937d909-650a-57e3-8a86-9bfb2703c190
-- title:
--   HCF: abs Det A mul exp Curve
-- statement:
--   The HCF construction uses the abs Det A mul exp Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurve.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurve.lean#L23-L30

import Mathlib
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_f2.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.absDetA_mul_expCurve (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (g : GA E a) (t : ℝ) :
    absDetA (g * expCurve E a t) = absDetA g * Real.exp (t * (a * Module.finrank ℚ E)) := by sorry
