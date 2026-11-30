-- Prove2me | Theorems.hex_f5.hex_17.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_fraction_smul_toLocalized
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.fraction_smul_toLocalized
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:32.172975+00:00
-- url     : https://prove2.me/theorems/f51734d4-b84b-59a7-b483-3daa22b0218d
-- title:
--   Etale Weight Gaps: fraction smul to Localized
-- statement:
--   The Etale Weight Gaps construction uses the fraction smul to Localized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L431-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L431-L434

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.fraction_smul_toLocalized (u : WeightFamilies.Wt D j) (k T : ℕ) (g : ↥(Vw X la N (addL (wt0 D j) wL k)))
    (f : ↥(Vw X la N (addL u wL T))) : fr0 X la w k g • toHK X la w u T f =
      toHK X la w u (k + T) ⟨g * f, mul_mem_Vw_addL X la g.2 f.2⟩ := by sorry
