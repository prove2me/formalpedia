-- Prove2me | Theorems.hex_f3.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_maDensity_eq_zero_915e92fa2115
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_maDensity_eq_zero_915e92fa2115
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:42:33.04538+00:00
-- url     : https://prove2.me/theorems/f382497b-158b-4fe0-93df-a458405b3995
-- title:
--   P2 M Ground Theory Heights  Heights Inter PFInt Zero ma Density eq zero 915e92fa2115: P2 M Ground Theory Heights  Heights Inter PFInt Zero ma Density eq zero 915e92fa2115
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter PFInt Zero ma Density eq zero 915e92fa2115 construction uses the P2 M Ground Theory Heights  Heights Inter PFInt Zero ma Density eq zero 915e92fa2115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFIntZero.lean#L66-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFIntZero.lean#L66-L104

import Mathlib
import Definitions.hex_a9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFIntZero
import Definitions.hex_c6.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExMapAlt
import Definitions.hex_b4.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeviOfRealSmulRight
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_1c.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFIntZeroMixed
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_f4.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFIntZero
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Matrix Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_maDensity_eq_zero_915e92fa2115 (hR : pointFormRank_holds.Statement)
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {d r : ℕ}
    {L : Fin d → HermLine ι} {L' : Fin d → HermLine ι'} (N : Fin r → HermLine ι') (hv : IsBlockMap κ v)
    (hQ : IsArithVar (imageZ v P') d) (hL : ∀ j, IsSmoothHerm (L j))
    (hLL : ∀ j, IsPullHerm κ v (L j) (L' j))
    {Ψ : (((k : K') → ι' k) → ℂ) →ₗ[ℂ] (Fin (d + r + 1) → ℂ)} {y : Fin (d + r) → ℂ}
    {w : ((k : K') → ι' k) → ℂ} {γ : (Fin (d + r) → ℂ) → (Σ k', ι' k') → ℂ} (hγ : IsSheet P' Ψ y w γ) :
    maDensity (fun j y' => Real.log ((Fin.append L' N j).h (γ y'))) y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PFIntZero».«maDensity_eq_zero» := P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_maDensity_eq_zero_915e92fa2115
