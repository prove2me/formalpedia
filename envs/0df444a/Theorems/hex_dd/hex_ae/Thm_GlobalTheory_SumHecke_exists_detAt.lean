-- Prove2me | Theorems.hex_dd.hex_ae.Thm_GlobalTheory_SumHecke_exists_detAt
-- name    : GlobalTheory.SumHecke.exists_detAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:22:21.223322+00:00
-- url     : https://prove2.me/theorems/ddae1ac5-cc6e-5878-ab33-418eaf2e2360
-- title:
--   Sum Hecke: exists det At
-- statement:
--   The Sum Hecke construction uses the exists det At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilOperatorIdempotentSumVacuumNormalisedSum.lean#L371-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilOperatorIdempotentSumVacuumNormalisedSum.lean#L371-L376

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.SumHecke.exists_detAt {a : AE D} (ha : a * a = a) (V : HSp D) (g : GA D V) : ∃ x, IsDetAt a V g x := by sorry
