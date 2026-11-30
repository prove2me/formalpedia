-- Prove2me | Theorems.hex_dc.hex_bf.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:09:23.546058+00:00
-- url     : https://prove2.me/theorems/dcbfc0c3-2941-4823-8b28-abaa1fbc43c9
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor ros pow  77614fd0cfe1: P2 M Reciprocity Theory Chart Restriction G Geo Tor ros pow  77614fd0cfe1
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor ros pow  77614fd0cfe1 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor ros pow  77614fd0cfe1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtUniq.lean#L180-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtUniq.lean#L180-L215

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1 (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (f g : A ⟶ A) [IsMonHom f] [IsMonHom g]
    (u : LB.Gen (LB.LinComb L.L (rosatiφ A f g) rosatiε)) (hu : u.IsGen)
    (n : LB.Gen.Corr L.L _ _ _ _ (LB.pullGen L.L _ _ u (zero2 A)) (LB.oneGen L.L)) {T : Over S} {z : T.left} {J}
    (hJ : Good L.L z J) {k : ℕ} {x m : T ⟶ A} (hx : x ^ k = 1) (hm : m ^ k = 1) (hf : m ≫ f = 1) :
    cubN (cubV c z J) k 1 m (x ≫ g) = cubN (cubV c z J) k 1 (x ≫ g) m := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«ros_pow'» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_pow__77614fd0cfe1
