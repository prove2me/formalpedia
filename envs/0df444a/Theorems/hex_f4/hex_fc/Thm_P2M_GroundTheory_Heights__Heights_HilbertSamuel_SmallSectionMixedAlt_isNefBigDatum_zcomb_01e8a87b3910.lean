-- Prove2me | Theorems.hex_f4.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isNefBigDatum_zcomb_01e8a87b3910
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isNefBigDatum_zcomb_01e8a87b3910
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:19:10.856475+00:00
-- url     : https://prove2.me/theorems/f4fcb696-1abc-5063-a277-24a84dd56769
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Nef Big Datum zcomb 01e8a87b3910: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Nef Big Da
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Nef Big Datum zcomb 01e8a87b3910 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Nef Big Datum zcomb 01e8a87b3910 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L288-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L288-L309

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isNefBigDatum_zcomb_01e8a87b3910 (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement)
    (hB : NefPlusAmpleDegree.Statement) {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {D : ℕ}
    {P0 : Ideal (MRing ι)} {M H : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {q p : ℕ} (hP : IsArithVar (mCoordIdeal y) (D + 1))
    (hP0 : P0 ≤ mCoordIdeal y) (hMs : IsSemipositiveRel P0 (mCoordIdeal y) M)
    (hMn : NefOnFibres (mCoordIdeal y) M.a) (hMc : IsConjInvariantH M) (hHa : H.a = fun _ => (1 : ℤ))
    (hHs : IsSemipositiveRel P0 (mCoordIdeal y) H) (hHc : IsConjInvariantH H) (hp : 1 ≤ p) :
    IsNefBigDatum P0 y D (HermLine.zcomb M H q p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionMixedAlt».«isNefBigDatum_zcomb» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isNefBigDatum_zcomb_01e8a87b3910
