-- Prove2me | Theorems.hex_f5.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_loc_eq_zero_91eb28e4b824
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_loc_eq_zero_91eb28e4b824
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:00.279205+00:00
-- url     : https://prove2.me/theorems/f599c138-8ab4-5d64-a109-ca4eaafd840a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper loc eq zero 91eb28e4b824: P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper loc eq zero 91eb28e4b824
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper loc eq zero 91eb28e4b824 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Skyscraper loc eq zero 91eb28e4b824 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtSkyscraper.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtSkyscraper.lean#L29-L40

import Mathlib
import Definitions.hex_7e.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtSkyscraper
import Definitions.hex_de.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtChartUnit
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_e9.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PClosedPtSkyscraper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ClosedPtSkyscraper
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_loc_eq_zero_91eb28e4b824 {N : Type} [AddCommGroup N] [Module (MRingOver S ι) N] {P : Ideal (MRingOver S ι)}
    (hkill : ∀ p ∈ P, ∀ n : N, p • n = 0) {J : ∀ k, Finset (ι k)}
    (hJ : ∃ k, ∃ i ∈ J k, (X ⟨k, i⟩ : MRingOver S ι) ∈ P) (x : LocalizedModule (KH.cellMon S J) N) :
    x = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ClosedPtSkyscraper».«loc_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtSkyscraper_loc_eq_zero_91eb28e4b824
