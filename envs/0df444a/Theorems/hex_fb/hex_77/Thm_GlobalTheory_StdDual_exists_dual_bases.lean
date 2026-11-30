-- Prove2me | Theorems.hex_fb.hex_77.Thm_GlobalTheory_StdDual_exists_dual_bases
-- name    : GlobalTheory.StdDual.exists_dual_bases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:53:45.612432+00:00
-- url     : https://prove2.me/theorems/fb770385-b0df-416e-a32a-325d095d3592
-- title:
--   Std Dual: exists dual bases
-- statement:
--   The Std Dual construction uses the exists dual bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardWeylLatticesFockDual.lean#L145-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardWeylLatticesFockDual.lean#L145-L235

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_69.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitriMonomialOfLowerTri
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriOfInterlaced
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockQWordRowActAdj
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriIntegral
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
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
open GlobalTheory GlobalTheory.StdDual

theorem GlobalTheory.StdDual.exists_dual_bases (n : ℕ) (ν : Fin n → ℕ) (hν : Antitone ν) [Fintype (Formalism.GradedWeylDivisibility.ssIdx n n ν)]
    [DecidableEq (Formalism.GradedWeylDivisibility.ssIdx n n ν)] :
    ∃ b d : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) ℚ,
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (bidSet ℚ n ν) ∧
      Submodule.span ℤ (Set.range d) = Submodule.span ℤ (wordSet ℚ n ν) ∧
      ∀ i j, Formalism.GradedWeylDivisibility.fockQ (b i) (d j) =
        if i = j then Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) else 0 := by sorry
