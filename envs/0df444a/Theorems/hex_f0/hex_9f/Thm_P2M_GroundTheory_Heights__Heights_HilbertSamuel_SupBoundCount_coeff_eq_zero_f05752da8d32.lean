-- Prove2me | Theorems.hex_f0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_coeff_eq_zero_f05752da8d32
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_coeff_eq_zero_f05752da8d32
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:45.210388+00:00
-- url     : https://prove2.me/theorems/f09f7226-f268-537d-b889-8d278810d0c9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count coeff eq zero f05752da8d32: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count coeff eq zero f05752da8d32
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count coeff eq zero f05752da8d32 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count coeff eq zero f05752da8d32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L36-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L36-L79

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_coeff_eq_zero_f05752da8d32 {y : (Σ k, ι k) → Ω} {r : ℕ} {f : Fin r → MRing ι}
    (hli : LinearIndependent ℤ fun k => aeval y (f k)) (hne : (mcPts (mCoordIdeal y)).Nonempty)
    {a : Fin r → ℂ} (h : ∀ z ∈ mcPts (mCoordIdeal y), ∑ k, a k * eval z (map (Int.castRingHom ℂ) (f k)) = 0) :
    a = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«coeff_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_coeff_eq_zero_f05752da8d32
