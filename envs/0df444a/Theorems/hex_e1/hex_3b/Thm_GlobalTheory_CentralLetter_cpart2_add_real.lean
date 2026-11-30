-- Prove2me | Theorems.hex_e1.hex_3b.Thm_GlobalTheory_CentralLetter_cpart2_add_real
-- name    : GlobalTheory.CentralLetter.cpart2_add_real
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:40.385186+00:00
-- url     : https://prove2.me/theorems/e13baf74-e937-5287-ab88-f283083dc115
-- title:
--   Central Letter: cpart2 add real
-- statement:
--   The Central Letter construction uses the cpart2 add real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MatrixUnitDerivEqTraceFreeAddDegree.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MatrixUnitDerivEqTraceFreeAddDegree.lean#L52-L63

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_17.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CentralLetter
variable {n : ℕ}

theorem GlobalTheory.CentralLetter.cpart2_add_real (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) :
    cpart2 ε (Z + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      cpart2 ε Z + ((((-r : ℝ)) : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
