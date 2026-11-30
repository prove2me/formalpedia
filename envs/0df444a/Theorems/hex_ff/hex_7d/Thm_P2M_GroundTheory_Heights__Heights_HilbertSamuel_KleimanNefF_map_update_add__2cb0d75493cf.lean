-- Prove2me | Theorems.hex_ff.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_map_update_add__2cb0d75493cf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_map_update_add__2cb0d75493cf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:51.749365+00:00
-- url     : https://prove2.me/theorems/ff7dbdf4-6fa1-5ff0-a295-3f64ab3908ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F map update add  2cb0d75493cf: P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F map update add  2cb0d75493cf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F map update add  2cb0d75493cf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Kleiman Nef F map update add  2cb0d75493cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanNefF.lean#L81-L88

import Mathlib
import Definitions.hex_20.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
import Definitions.hex_4b.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefProductNonneg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_54.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomog
import Definitions.hex_61.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomogIdeal
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_3e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanNefF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KleimanNefF
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_map_update_add__2cb0d75493cf {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)} {n : ℕ}
    (hV : IsProjVarF V n) (L : Fin n → K → ℤ) (j : Fin n) (x y : K → ℤ) :
    I V n (Function.update L j (x + y)) = I V n (Function.update L j x) + I V n (Function.update L j y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KleimanNefF».«map_update_add₂» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanNefF_map_update_add__2cb0d75493cf
