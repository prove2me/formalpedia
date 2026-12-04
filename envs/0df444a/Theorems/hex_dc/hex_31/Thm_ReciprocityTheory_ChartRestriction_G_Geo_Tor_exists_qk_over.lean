-- Prove2me | Theorems.hex_dc.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_qk_over
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk_over
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:14.867311+00:00
-- url     : https://prove2.me/theorems/dc31f560-e8fb-5f91-91c8-891e8c2e0d5a
-- title:
--   Tor: exists qk over
-- statement:
--   The Tor construction uses the exists qk over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L295-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L295-L319

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk_over [IsAlgClosed F] (hB : D.TauBimult) {n : ℕ} (hn : 0 < n) (z : D.X) (b : TF (R := R) F ⟶ D.P.A)
    (hb : b ^ n = cP D _ z) : ∃ q : QkPt D F n, q.y = z ∧ q.g.b = b := by sorry
