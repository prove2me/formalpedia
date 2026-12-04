-- Prove2me | Theorems.hex_fb.hex_80.Thm_GroundTheory_Global_Elliptic_exists_idealLattice_of_latticeEnd_eq
-- name    : GroundTheory.Global.Elliptic.exists_idealLattice_of_latticeEnd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:49:25.495376+00:00
-- url     : https://prove2.me/theorems/fb800655-3e92-51c8-9ed1-8b6a02094c2e
-- title:
--   Elliptic: exists ideal Lattice of lattice End eq
-- statement:
--   The Elliptic construction uses the exists ideal Lattice of lattice End eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L214-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L214-L299

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.exists_idealLattice_of_latticeEnd_eq (L : PeriodPair) (hL : latticeEnd L = cmRing σ) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : ℂ), c ≠ 0 ∧
      (L.lattice : Set ℂ) = (c * ·) '' idealLattice σ I := by sorry
