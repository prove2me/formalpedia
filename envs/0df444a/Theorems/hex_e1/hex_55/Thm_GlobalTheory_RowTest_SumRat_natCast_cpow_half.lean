-- Prove2me | Theorems.hex_e1.hex_55.Thm_GlobalTheory_RowTest_SumRat_natCast_cpow_half
-- name    : GlobalTheory.RowTest.SumRat.natCast_cpow_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:17:02.399897+00:00
-- url     : https://prove2.me/theorems/e1558a36-43b9-57f0-a124-2cb3328c1eb4
-- title:
--   Sum Rat: nat Cast cpow half
-- statement:
--   The Sum Rat construction uses the nat Cast cpow half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestRationalSumsOfFiniteSumsMeaningful.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestRationalSumsOfFiniteSumsMeaningful.lean#L26-L32

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_8d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedFlipTensorValuesMemCoeffFieldStatement
import Definitions.hex_e7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffsStatement
import Definitions.hex_6b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnNormalizedKernelChainCoeffFieldStatement
import Definitions.hex_e2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientFieldStatement
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalFormCoordinatesCoeffMemCoefficientFieldStatement
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRationalSumsOfFiniteSumsMeaningful
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_85.Thm_GlobalTheory_MovedField_natCast_cpow_half
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.RowTest GlobalTheory.RowTest.SumRat
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.RowTest.SumRat.natCast_cpow_half (N : ℕ) (n : ℤ) : (N : ℂ) ^ ((n : ℂ) / 2) = ((Real.sqrt N : ℝ) : ℂ) ^ n := by sorry
