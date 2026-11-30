-- Prove2me | Theorems.hex_ee.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_ext
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:02:04.218847+00:00
-- url     : https://prove2.me/theorems/ee3d77b2-a94f-5d1c-98a5-9c9f106c93da
-- title:
--   Etale Weight Gaps: exists ext
-- statement:
--   The Etale Weight Gaps construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L196-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L196-L212

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_ext (φ : B.Cusp j ka →ₗ[B.KO] B.KO) :
    ∃ φ1 : ↥(Vw X la N ka) →ₗ[Kp X la N] Kp X la N, ∀ F, φ1 (uV X la N ka F) = jF X la N (MvPolynomial.C (φ F)) := by sorry
