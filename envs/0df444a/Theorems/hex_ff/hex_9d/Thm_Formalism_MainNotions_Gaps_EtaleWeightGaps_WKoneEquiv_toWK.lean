-- Prove2me | Theorems.hex_ff.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_WKoneEquiv_toWK
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.WKoneEquiv_toWK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:05:00.370666+00:00
-- url     : https://prove2.me/theorems/ff9d7579-f2c1-473b-b5ea-133a0f7055c8
-- title:
--   Etale Weight Gaps: WKone Equiv to WK
-- statement:
--   The Etale Weight Gaps construction uses the WKone Equiv to WK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L618-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L618-L619

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.WKoneEquiv_toWK (u : WeightFamilies.Wt D j) (x : ↥(HK X la w u)) :
    WKoneEquiv X la w u (toWK X la w u 1 x) = toA0K X la w u x := by sorry
