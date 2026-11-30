-- Prove2me | Theorems.hex_f4.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_generators_le_thetaSpan
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.generators_le_thetaSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:32.252137+00:00
-- url     : https://prove2.me/theorems/f4199ee4-f649-5444-b797-f77b0ee4b663
-- title:
--   Etale Weight Gaps: generators le theta Span
-- statement:
--   The Etale Weight Gaps construction uses the generators le theta Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L109-L118

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.generators_le_thetaSpan (hΘ : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (hth : ∀ i, G.th' i ∈ X.Thc S.sF wF) :
    N1 G la ≤ Th1 X la G.N (addL wF wL T) S wL wF T := by sorry
