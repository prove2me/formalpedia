-- Prove2me | Theorems.hex_df.hex_3d.Thm_GlobalTheory_TuplePoint_exists_iso_lbPow
-- name    : GlobalTheory.TuplePoint.exists_iso_lbPow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:10:07.923184+00:00
-- url     : https://prove2.me/theorems/df3dea72-dc2c-5221-adc6-b0cc7892c98b
-- title:
--   Tuple Point: exists iso lb Pow
-- statement:
--   The Tuple Point construction uses the exists iso lb Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L409-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L409-L480

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}

theorem GlobalTheory.TuplePoint.exists_iso_lbPow [IsReduced X] {η : Sp L ⟶ X} [IsDominant η] {π : X ⟶ PSpace o r}
    (hπ : η ≫ π = point o t ht) {z : Fin (M + 1) → L} {hz : z ≠ 0} {φ : X ⟶ PSpace o M}
    (hφ : η ≫ φ = point o z hz) {e : ℕ} (c : Fin (r + 1) → Fin (M + 1))
    (hc : ∀ j, z (c j) = t j ^ e) (hle : ∀ j, π ⁻¹ᵁ chart o r j ≤ φ ⁻¹ᵁ chart o M (c j)) :
    ∃ w : LB.Iso (lbPow ((O1 o r).pull π) e) ((O1 o M).pull φ), w.IsGen ∧
      ∀ (k : PUnit → Fin (M + 1)) (j : PUnit → PUnit → Fin (r + 1)),
        ⊤ ≤ η ⁻¹ᵁ (((O1 o M).pull φ).U k ⊓ (lbPow ((O1 o r).pull π) e).U j) →
        valR η _ (w.s (k, j)).val = t (j PUnit.unit PUnit.unit) ^ e / z (k PUnit.unit) := by sorry
