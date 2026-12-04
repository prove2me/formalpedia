-- Prove2me | Theorems.hex_ed.hex_2d.Thm_GlobalTheory_LowRow_isEnum_unique
-- name    : GlobalTheory.LowRow.isEnum_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:18:27.000907+00:00
-- url     : https://prove2.me/theorems/ed2dd2f4-91a6-5105-9ac9-7dfe6319c776
-- title:
--   Low Row: is Enum unique
-- statement:
--   The Low Row construction uses the is Enum unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftModelHolomorphicOverReflexField.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftModelHolomorphicOverReflexField.lean#L17-L39

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsModelHolomorphicIntegralExtremalWeight
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiOfOverK
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_86.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelHolomorphicOverReflexField
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRow

theorem GlobalTheory.LowRow.isEnum_unique {n : ℕ} {S : SPar} {lam lam' : Fin n → ℝ} {ε ε' : Fin n → Bool}
    (h : IsEnum S lam ε) (h' : IsEnum S lam' ε') : lam = lam' ∧ ε = ε' := by sorry
