-- Prove2me | Theorems.hex_f0.hex_86.Thm_GlobalTheory_GramLoc_exists_common_denom
-- name    : GlobalTheory.GramLoc.exists_common_denom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:51:06.649441+00:00
-- url     : https://prove2.me/theorems/f08697bb-01eb-5931-b060-4d0b47b0017b
-- title:
--   Gram Loc: exists common denom
-- statement:
--   The Gram Loc construction uses the exists common denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GramLocallyUnimodular.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GramLocallyUnimodular.lean#L19-L35

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_e9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramLocallyUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.GramLoc

theorem GlobalTheory.GramLoc.exists_common_denom {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (p : Ideal R) [p.IsPrime] (L M : Submodule R W) (hM : M.FG) (h : M ≤ Formalism.HermitianLatticesTheory.localization₂ p L) :
    ∃ s : R, s ∉ p ∧ ∀ y ∈ M, s • y ∈ L := by sorry
