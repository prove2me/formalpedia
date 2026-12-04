-- Prove2me | Theorems.hex_e5.hex_f0.Thm_GroundTheory_ProfCoh_coe_invariantsConj_apply
-- name    : GroundTheory.ProfCoh.coe_invariantsConj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:46:09.32164+00:00
-- url     : https://prove2.me/theorems/e5f0bc7e-b543-5112-8817-1a64d0c525bc
-- title:
--   Prof Coh: coe invariants Conj apply
-- statement:
--   The Prof Coh construction uses the coe invariants Conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L62-L64

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.coe_invariantsConj_apply (g : G) (a : (Rep.res N.subtype A).ρ.invariants) :
    ((invariantsConj A N g a : (Rep.res N.subtype A).ρ.invariants) : A) = A.ρ g a := by sorry

attribute [defeq] GroundTheory.ProfCoh.coe_invariantsConj_apply
