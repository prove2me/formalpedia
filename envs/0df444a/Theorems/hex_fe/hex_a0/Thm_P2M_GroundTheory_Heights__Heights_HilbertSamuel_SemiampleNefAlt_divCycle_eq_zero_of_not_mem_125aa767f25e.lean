-- Prove2me | Theorems.hex_fe.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_125aa767f25e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_125aa767f25e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:37:19.05579+00:00
-- url     : https://prove2.me/theorems/fea003d5-05cd-42c0-b6ac-280567833b8c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem 125aa767f25e: P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem 125aa767f25e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem 125aa767f25e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L123-L129

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_125aa767f25e {P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    {f : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι} {U : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)} (hf : f ∉ U) :
    NumbersDVR.divCycle P f U = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SemiampleNefAlt».«divCycle_eq_zero_of_not_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_125aa767f25e
