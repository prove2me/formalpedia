-- Prove2me | Theorems.hex_e0.hex_86.Thm_FD1D_HierarchicalDynamics_double_inBlock_partition
-- name    : FD1D.HierarchicalDynamics.double_inBlock_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:22:14.979811+00:00
-- url     : https://prove2.me/theorems/e08656bc-da40-4f8c-8aa3-f73da618fb9e
-- title:
--   Hierarchical Dynamics: double in Block partition
-- statement:
--   The Hierarchical Dynamics construction uses the double in Block partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L465-L509
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L465-L509

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.double_inBlock_partition
    {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (deleteWeight : ι → ℝ) (arrivalWeight : κ → ℝ)
    (deleteSet : Finset ι) (arrivalSet : Finset κ)
    (q p : ℝ)
    (hdeleteSum : ∑ i, deleteWeight i = 1)
    (harrivalSum : ∑ j, arrivalWeight j = 1)
    (hq : ∑ i ∈ deleteSet, deleteWeight i = q)
    (hp : ∑ j ∈ arrivalSet, arrivalWeight j = p)
    (f : Bool → Bool → ℝ) :
    (∑ i, ∑ j,
        deleteWeight i * arrivalWeight j *
          f (inBlock deleteSet i) (inBlock arrivalSet j)) =
      ∑ deleted : Bool, ∑ arrived : Bool,
        bernoulliMass q deleted * bernoulliMass p arrived *
          f deleted arrived := by sorry
