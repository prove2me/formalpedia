-- Prove2me | Theorems.hex_f6.hex_ed.Thm_GlobalTheory_CanonLB_jacobian_baseChange
-- name    : GlobalTheory.CanonLB.jacobian_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:14:38.610203+00:00
-- url     : https://prove2.me/theorems/f6ed4023-0b2a-4042-86b8-3fb63570b7cc
-- title:
--   Canon LB: jacobian base Change
-- statement:
--   The Canon LB construction uses the jacobian base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageOfIsPullback.lean#L192-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageOfIsPullback.lean#L192-L199

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory
open GlobalTheory.CanonLB
open TopForm LB
variable {k k' : Type} [CommRing k] [CommRing k'] {σ : k →+* k'} {Y Y' : Scheme.{0}}
  {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {φ : Y' ⟶ Y} {D : ℕ}
  [SmoothOfRelativeDimension D p] [SmoothOfRelativeDimension D p']

theorem GlobalTheory.CanonLB.jacobian_baseChange (H : IsPullback φ p' p (spMap σ)) (K : CanonLB p D)
    (i : (K.bundle.pull φ).ι) {V : Y.Opens} (hV : V ≤ K.bundle.U (i PUnit.unit)) {W : Y'.Opens}
    (hW : W ≤ (K.bundle.pull φ).U i) (h : W ≤ φ ⁻¹ᵁ V) (f : Fin D → Γ(Y, V)) :
    (K.baseChange H).jacobian i hW (fun a => (φ.appLE V W h).hom (f a)) =
      (φ.appLE V W h).hom (K.jacobian (i PUnit.unit) hV f) := by sorry
