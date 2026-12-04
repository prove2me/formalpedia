-- Prove2me | Theorems.hex_e2.hex_dd.Thm_P2M_GroundTheory_Arith_SchemeCoh_mem_range_formal__of_mem_towerLimit_edb9d71b1e22
-- name    : P2M_GroundTheory_Arith_SchemeCoh_mem_range_formal__of_mem_towerLimit_edb9d71b1e22
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:39.475758+00:00
-- url     : https://prove2.me/theorems/e2dd9550-3c04-58d1-b737-e0e128af7b72
-- title:
--   P2 M Ground Theory Arith Scheme Coh mem range formal  of mem tower Limit edb9d71b1e22: P2 M Ground Theory Arith Scheme Coh mem range formal  of mem tower Limit edb9d71b1e22
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh mem range formal  of mem tower Limit edb9d71b1e22 construction uses the P2 M Ground Theory Arith Scheme Coh mem range formal  of mem tower Limit edb9d71b1e22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCompare.lean#L52-L66

import Mathlib
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)
variable {I F q}

theorem P2M_GroundTheory_Arith_SchemeCoh_mem_range_formal__of_mem_towerLimit_edb9d71b1e22 {c : ℕ}
    (hQ : ∀ n, towerComp (E := fun m => formalQ I F q m) (formalτQ I F q) n c = 0)
    {x : ∀ n, Sheaf.H.{u} (modulesAb (quotPow I F n)) q} (hx : x ∈ towerLimit (E := fun m => Sheaf.H.{u} (modulesAb (quotPow I F m)) q) (formalτE I F q))
    (n : ℕ) : x n ∈ LinearMap.range (formalβ I F q n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«mem_range_formalβ_of_mem_towerLimit» := P2M_GroundTheory_Arith_SchemeCoh_mem_range_formal__of_mem_towerLimit_edb9d71b1e22
