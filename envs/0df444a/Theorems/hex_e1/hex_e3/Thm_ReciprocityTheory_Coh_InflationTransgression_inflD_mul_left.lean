-- Prove2me | Theorems.hex_e1.hex_e3.Thm_ReciprocityTheory_Coh_InflationTransgression_inflD_mul_left
-- name    : ReciprocityTheory.Coh.InflationTransgression.inflD_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:51:27.125469+00:00
-- url     : https://prove2.me/theorems/e1e30065-574e-4175-ab76-811f1472b19f
-- title:
--   Inflation Transgression: infl D mul left
-- statement:
--   The Inflation Transgression construction uses the infl D mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/TransgressionA.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/TransgressionA.lean#L208-L211

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_b9.hex_82.Def_ReciprocityTheory_GroupCohomology_Section
import Definitions.hex_06.hex_68.Def_ReciprocityTheory_GroupCohomology_TransgressionA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationTransgression
open ReciprocityTheory.Gal ReciprocityTheory.Coh
universe u
noncomputable section
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep R G) (N : Subgroup G) [N.Normal] (y : G → M.V) (hy1 : y 1 = 0)
  (hD : InflD M N (D1 M y))
include hy1 hD

theorem ReciprocityTheory.Coh.InflationTransgression.inflD_mul_left (n : N) (a : G) : y (n * a) = y n + M.rho n (y a) := by sorry
