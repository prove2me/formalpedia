-- Prove2me | Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
-- name    : GlobalTheory.TuplePoint.valR_linComb_g
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:15:34.850055+00:00
-- url     : https://prove2.me/theorems/f5a9994b-deca-435e-9565-7a5ad892bbfa
-- title:
--   Tuple Point: val R lin Comb g
-- statement:
--   The Tuple Point construction uses the val R lin Comb g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L379-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean#L379-L387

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
variable (η : Sp L ⟶ X) {U V : X.Opens}

theorem GlobalTheory.TuplePoint.valR_linComb_g (B : LB Y) (g : X ⟶ Y) (n : ℤ) (i j : PUnit → B.ι)
    (h : ⊤ ≤ η ⁻¹ᵁ (LB.wchart B (fun _ => g) i ⊓ LB.wchart B (fun _ => g) j)) :
    valR η (LB.wchart B (fun _ => g) i ⊓ LB.wchart B (fun _ => g) j)
        ((LB.LinComb B (K := PUnit) (fun _ => g) (fun _ => n)).g i j).val =
      valR (η ≫ g) _ (B.g (i PUnit.unit) (j PUnit.unit)).val ^ n := by sorry
