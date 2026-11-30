-- Prove2me | Theorems.hex_f6.hex_06.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_BlowUpLemma_hyp_12605ab57471
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_BlowUpLemma_hyp_12605ab57471
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:22:42.958577+00:00
-- url     : https://prove2.me/theorems/f6062df8-9253-51cc-855d-f1530bd6c573
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Blow Up Lemma hyp 12605ab57471: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bu
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Blow Up Lemma hyp 12605ab57471 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Blow Up Lemma hyp 12605ab57471 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SameGenericSymm.lean#L280-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SameGenericSymm.lean#L280-L297

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_BlowUpLemma_hyp_12605ab57471 :
    Nat.Prime 2 ∧ IsUnit uG ∧ gG ^ 2 = uG * ((2 : ℕ) : GO) ∧
      IsModelOver GO (mcIdeal GO (ptCoord (Ω := FractionRing GaussianInt))) 0 ∧
      SameGeneric GO (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) ∧
      LatLE GO (ptCoord (Ω := FractionRing GaussianInt)) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) ∧
      (∀ s, mseg (ptCoord (Ω := FractionRing GaussianInt)) s ≠ 0 → ∀ v ∈ (std1 GO (ptCoord (Ω := FractionRing GaussianInt))).lat s,
        algebraMap GO (FractionRing GaussianInt) gG • v ∈
          (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)).lat s) ∧
      SameGeneric GO (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) ∧
      LatLE GO (ptCoord (Ω := FractionRing GaussianInt)) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) ∧
      IsFrobPres GO 2 (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt)))
        (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt)))
        (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) frobSq := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«NumbersDVR».«Bundles».«BlowUpLemma».«hyp» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_BlowUpLemma_hyp_12605ab57471
