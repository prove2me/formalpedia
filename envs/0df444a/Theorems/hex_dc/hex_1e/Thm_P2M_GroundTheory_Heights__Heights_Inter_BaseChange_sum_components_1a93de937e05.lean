-- Prove2me | Theorems.hex_dc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:19:14.286706+00:00
-- url     : https://prove2.me/theorems/dc1e5e61-8e27-4ecc-9f35-0ad93b050791
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change sum components 1a93de937e05: P2 M Ground Theory Heights  Heights Inter Base Change sum components 1a93de937e05
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change sum components 1a93de937e05 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change sum components 1a93de937e05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L207-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L207-L247

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05 {P0 : Ideal (MRing ι ℚ)} {e : ℕ} (hP : IsProjVarQ P0 (e + 1))
    {s : MRing ι ℚ} (hsP : s ∉ P0)
    (hm : ∀ W ∈ comps P0 s, ∀ Wa ∈ (extC W).minimalPrimes,
      NumbersDVR.divCycle P0 s W = ∑ᶠ Z ∈ (extC P0).minimalPrimes, NumbersDVR.divCycle Z (sC s) Wa)
    (F : Ideal (MRing ι ℂ) → ℝ) :
    ∑ᶠ Z ∈ (extC P0).minimalPrimes, ∑ᶠ Wa ∈ comps Z (sC s),
        (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa =
      ∑ᶠ W ∈ comps P0 s, (NumbersDVR.divCycle P0 s W : ℝ) * ∑ᶠ Wa ∈ (extC W).minimalPrimes, F Wa := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«sum_components» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05
