-- Prove2me | Theorems.hex_e3.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_algebraMap
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:00:27.148064+00:00
-- url     : https://prove2.me/theorems/e33d127b-1dd6-5fe8-b592-09a2bb026e8b
-- title:
--   Etale Weight Gaps: hasse Rp algebra Map
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L644-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L644-L651

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_algebraMap (β : Idx D j N →₀ ℕ) (k : Kp X la N) :
    hasseRp X la N β (algebraMap (Kp X la N) (Rp X la N) k) =
      algebraMap (Kp X la N) (Rp X la N) (hasseKp X la N β k) := by sorry
