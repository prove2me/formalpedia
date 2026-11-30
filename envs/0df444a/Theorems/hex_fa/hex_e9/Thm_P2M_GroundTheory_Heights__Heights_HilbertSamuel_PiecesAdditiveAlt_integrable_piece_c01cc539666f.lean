-- Prove2me | Theorems.hex_fa.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_integrable_piece_c01cc539666f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_integrable_piece_c01cc539666f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:17.702142+00:00
-- url     : https://prove2.me/theorems/fae92ca7-065c-52b9-a2f6-6b63f2a58fc4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt integrable piece c01cc539666f: P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt integrable piece c01cc53966
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt integrable piece c01cc539666f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt integrable piece c01cc539666f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPiecesAdditive.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPiecesAdditive.lean#L90-L115

import Mathlib
import Definitions.hex_6a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPiecesAdditive
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_91.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPiecesAdditive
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set MeasureTheory Manifold EmbeddingWeight
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PiecesAdditiveAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_integrable_piece_c01cc539666f (hInt : PtsIntegrableStatement) {P : Ideal (MRing ι)} {e : ℕ}
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {L : Fin e → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (hL : ∀ j, IsSmoothHerm (L j))
    {J : Type} [Fintype J] {S : J → Set ((Σ k, ι k) → ℂ)} (hS : ∀ i, IsClosed (S i))
    (hsm : ∀ i (t : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, t k ≠ 0) → z ∈ S i →
      (fun p => t p.1 * z p) ∈ S i)
    (huniq : ∀ z ∈ mcPts P, ∃! i, z ∈ S i) (i : J) :
    Integrable (fun y => ∑ᶠ w ∈ fibre P Ψ y,
      sheetDensity P Ψ (pot L) ((S i).indicator fun _ => (1 : ℝ)) y w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PiecesAdditiveAlt».«integrable_piece» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_integrable_piece_c01cc539666f
