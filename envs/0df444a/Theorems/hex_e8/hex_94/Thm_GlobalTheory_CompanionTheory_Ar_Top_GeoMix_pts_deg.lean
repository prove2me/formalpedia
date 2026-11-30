-- Prove2me | Theorems.hex_e8.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_pts_deg
-- name    : GlobalTheory.CompanionTheory.Ar.Top.GeoMix.pts_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:27:22.845797+00:00
-- url     : https://prove2.me/theorems/e8947969-9b79-5bd9-a6aa-87ece35428ae
-- title:
--   Geo Mix: pts deg
-- statement:
--   The Geo Mix construction uses the pts deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LogIntegralMultilinear.lean#L177-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LogIntegralMultilinear.lean#L177-L188

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionSystemDegreeStatement
import Definitions.hex_fb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionConstantMetricStatement
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_dd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.GeoMix
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Top.GeoMix.pts_deg (II : IntersectionSystem) (hII : IsFullIntersectionSystem II) (P : Ideal (MRing ι))
    {e : ℕ} (L L' : Fin e → HermLine ι) (hP : IsArithVar P (e + 1)) (hL : ∀ j, IsSmoothHerm (L j))
    (hL' : ∀ j, IsSmoothHerm (L' j)) (ha : ∀ k, (L' k).a = (L k).a) :
    ptsIntegral P (fun k z => Real.log ((L' k).h z)) (fun _ => 1) =
      ptsIntegral P (fun k z => Real.log ((L k).h z)) (fun _ => 1) := by sorry
