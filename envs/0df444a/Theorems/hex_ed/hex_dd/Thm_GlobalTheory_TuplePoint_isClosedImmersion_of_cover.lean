-- Prove2me | Theorems.hex_ed.hex_dd.Thm_GlobalTheory_TuplePoint_isClosedImmersion_of_cover
-- name    : GlobalTheory.TuplePoint.isClosedImmersion_of_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:10:04.110007+00:00
-- url     : https://prove2.me/theorems/eddd093c-33cd-5e71-bb05-ca46c256d3fe
-- title:
--   Tuple Point: is Closed Immersion of cover
-- statement:
--   The Tuple Point construction uses the is Closed Immersion of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L315-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L315-L347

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

theorem GlobalTheory.TuplePoint.isClosedImmersion_of_cover (φ : X ⟶ Y) (hcl : IsClosed (Set.range φ)) {ι : Type}
    (V : ι → Y.Opens) (hV : ∀ a, IsAffineOpen (V a)) (hU : ∀ a, IsAffineOpen (φ ⁻¹ᵁ V a))
    (hs : ∀ a, Function.Surjective (φ.app (V a)).hom) (hc : ⨆ a, φ ⁻¹ᵁ V a = ⊤) :
    IsClosedImmersion φ := by sorry
