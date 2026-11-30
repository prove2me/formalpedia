-- Prove2me | Theorems.hex_e8.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_update_tensorPowH_9d9664c93a5d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_update_tensorPowH_9d9664c93a5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:17.008828+00:00
-- url     : https://prove2.me/theorems/e8b3c605-3483-5692-8e77-8d70bec6e4b9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Top update tensor Pow H 9d9664c93a5d: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Top update tensor Pow H 9d9664c93a5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Top update tensor Pow H 9d9664c93a5d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Top update tensor Pow H 9d9664c93a5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockTop.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockTop.lean#L51-L63

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_0c.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ArithSystem
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_fd.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockTop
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockTop
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_update_tensorPowH_9d9664c93a5d {I : AllFam} (hI : I.IsFamily) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P n)
    {L : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} (hL : ∀ j, IsSmoothHerm (L j)) (j : Fin n) {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} (hA : IsSmoothHerm A)
    (t : ℕ) :
    I K ι P n (Function.update L j (tensorPowH A t)) = ((t + 1 : ℕ) : ℝ) * I K ι P n (Function.update L j A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockTop».«update_tensorPowH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_update_tensorPowH_9d9664c93a5d
