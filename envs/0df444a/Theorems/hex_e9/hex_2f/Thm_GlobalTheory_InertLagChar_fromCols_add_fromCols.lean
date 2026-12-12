-- Prove2me | Theorems.hex_e9.hex_2f.Thm_GlobalTheory_InertLagChar_fromCols_add_fromCols
-- name    : GlobalTheory.InertLagChar.fromCols_add_fromCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:24:38.942115+00:00
-- url     : https://prove2.me/theorems/e92f340f-1aee-5053-b87b-d77c50311557
-- title:
--   Inert Lag Char: from Cols add from Cols
-- statement:
--   The Inert Lag Char construction uses the from Cols add from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L31-L33

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormEqZeroOfLagrangianAtPlace
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilOperatorDiagonalIntegralHeisenbergPoi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertLagChar

theorem GlobalTheory.InertLagChar.fromCols_add_fromCols {R : Type} [Add R] {a b c : Type} (x z : Matrix a b R) (y w : Matrix a c R) :
    Matrix.fromCols x y + Matrix.fromCols z w = Matrix.fromCols (x + z) (y + w) := by sorry
