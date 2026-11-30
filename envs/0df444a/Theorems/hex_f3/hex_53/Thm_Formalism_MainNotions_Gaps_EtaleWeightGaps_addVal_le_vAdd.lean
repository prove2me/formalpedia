-- Prove2me | Theorems.hex_f3.hex_53.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_addVal_le_vAdd
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.addVal_le_vAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:07:55.040172+00:00
-- url     : https://prove2.me/theorems/f353f1d3-33d6-4406-a19c-c8a8ba2b647e
-- title:
--   Etale Weight Gaps: add Val le v Add
-- statement:
--   The Etale Weight Gaps construction uses the add Val le v Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L81-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L81-L175

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.addVal_le_vAdd (p : MvPolynomial (Idx D j N) B.KO) (β : Idx D j N →₀ ℕ) (r : Op X la N) (hβ : p.coeff β ≠ 0)
    (hr : algebraMap (Op X la N) (Kp X la N) r = jF X la N p) :
    IsDiscreteValuationRing.addVal (Op X la N) r ≤ ((vAdd la (p.coeff β)).toNat : ℕ∞) := by sorry
