-- Prove2me | Theorems.hex_f5.hex_81.Thm_GlobalTheory_Vert_Model_exists_chart_trdeg_eq_relDim
-- name    : GlobalTheory.Vert.Model.exists_chart_trdeg_eq_relDim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:38.976927+00:00
-- url     : https://prove2.me/theorems/f581695a-a387-592c-9d98-bd40c149ccd1
-- title:
--   Model: exists chart trdeg eq rel Dim
-- statement:
--   The Model construction uses the exists chart trdeg eq rel Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartTrdegEqRelDim.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartTrdegEqRelDim.lean#L21-L58

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_8d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
open TensorProduct

theorem GlobalTheory.Vert.Model.exists_chart_trdeg_eq_relDim {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z : Model O) (W : Set Z.X) (hW : IsOpen W)
    (hη : genericPoint Z.X ∈ W) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra O A)
      (_ : Algebra.FiniteType O A) (_ : FaithfulSMul O A) (j : Spec (.of A) ⟶ Z.X)
      (_ : IsOpenImmersion j), Set.range j ⊆ W ∧
      j ≫ Z.str = Spec.map (CommRingCat.ofHom (algebraMap O A)) ∧
      Algebra.trdeg O A = Z.relDim := by sorry
