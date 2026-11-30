-- Prove2me | Theorems.hex_e3.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdKp_hasseKp
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdKp_hasseKp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:08.31165+00:00
-- url     : https://prove2.me/theorems/e38d4aca-8b3a-55b4-9a04-165e5a3eaae5
-- title:
--   Etale Weight Gaps: pd Kp hasse Kp
-- statement:
--   The Etale Weight Gaps construction uses the pd Kp hasse Kp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L597-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L597-L598

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdKp_hasseKp (p : Idx D j N) (β : Idx D j N →₀ ℕ) (x : Kp X la N) :
    pdKp X la N p (hasseKp X la N β x) = (β p + 1) • hasseKp X la N (β + Finsupp.single p 1) x := by sorry
