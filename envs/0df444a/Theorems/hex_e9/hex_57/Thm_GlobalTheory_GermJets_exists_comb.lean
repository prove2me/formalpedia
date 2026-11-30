-- Prove2me | Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
-- name    : GlobalTheory.GermJets.exists_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:38.187802+00:00
-- url     : https://prove2.me/theorems/e9572831-86e6-54c3-a506-cfb14f062fce
-- title:
--   Germ Jets: exists comb
-- statement:
--   The Germ Jets construction uses the exists comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsGenOfTop.lean#L65-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsGenOfTop.lean#L65-L106

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets

theorem GlobalTheory.GermJets.exists_comb {V F κ : Type} [CommRing V] [Field F] [Finite κ] (φ : V →+* F) (v : AddValuation F (WithTop ℚ))
    (hφ : ∀ x, 0 ≤ v (φ x)) (n : ℕ) {l : ℕ} (gi : Fin l → MvPowerSeries κ V)
    (hs : Submodule.span V (Set.range fun i => JetSer.toJet n (gi i)) = ⊤) (g : MvPowerSeries κ F)
    (hg : ∀ mo, 0 ≤ v (MvPowerSeries.coeff mo g)) :
    ∃ c : Fin l → F, (∀ i, 0 ≤ v (c i)) ∧
      (∀ mo, 0 ≤ v (MvPowerSeries.coeff mo (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map φ (gi i)))) ∧
      ∀ mo : κ →₀ ℕ, mo.degree ≤ n →
        MvPowerSeries.coeff mo (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map φ (gi i)) = MvPowerSeries.coeff mo g := by sorry
