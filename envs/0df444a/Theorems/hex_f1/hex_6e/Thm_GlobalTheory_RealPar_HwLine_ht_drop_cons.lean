-- Prove2me | Theorems.hex_f1.hex_6e.Thm_GlobalTheory_RealPar_HwLine_ht_drop_cons
-- name    : GlobalTheory.RealPar.HwLine.ht_drop_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:27:57.261939+00:00
-- url     : https://prove2.me/theorems/f16ec85e-dbf4-5d37-a987-8c436a9c0c70
-- title:
--   Hw Line: ht drop cons
-- statement:
--   The Hw Line construction uses the ht drop cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HighestWeightLineOfKTypeMultiplicityOne.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HighestWeightLineOfKTypeMultiplicityOne.lean#L25-L30

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_c1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HighestWeightLineOfKTypeMultiplicityOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_8d.hex_47.Thm_GlobalTheory_RealPar_HwGen_drop_cons
import Theorems.hex_b7.hex_14.Thm_GlobalTheory_RealPar_HwGen_mono_stable
import Theorems.hex_77.hex_10.Thm_GlobalTheory_RealPar_HwGen_mono_weight
import Theorems.hex_bf.hex_cb.Thm_GlobalTheory_RealPar_HwGen_weight_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwLine
open GlobalTheory.RealPar.HwGen (PosRoot mono drop drop_cons mono_weight mono_stable weight_of_mem_span cnt)
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.HwLine.ht_drop_cons (r : PosRoot p q) (l : List (PosRoot p q)) :
    ∑ x, ht x * drop l x < ∑ x, ht x * drop (r :: l) x := by sorry
