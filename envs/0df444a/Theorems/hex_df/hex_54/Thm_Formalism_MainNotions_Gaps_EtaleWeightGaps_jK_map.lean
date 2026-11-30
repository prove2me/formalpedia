-- Prove2me | Theorems.hex_df.hex_54.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jK_map
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.jK_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:07:23.82296+00:00
-- url     : https://prove2.me/theorems/df54b362-32f0-4e56-861c-bc6ff9482d58
-- title:
--   Etale Weight Gaps: j K map
-- statement:
--   The Etale Weight Gaps construction uses the j K map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L28-L41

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.jK_map (q : Pol X la N) : jK X la N (MvPolynomial.map (algebraMap (X.Ol la) (X.Kl la)) q) =
    algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) q) := by sorry
