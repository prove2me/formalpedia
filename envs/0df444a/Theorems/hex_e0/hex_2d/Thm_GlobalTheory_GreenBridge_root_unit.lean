-- Prove2me | Theorems.hex_e0.hex_2d.Thm_GlobalTheory_GreenBridge_root_unit
-- name    : GlobalTheory.GreenBridge.root_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:26.914419+00:00
-- url     : https://prove2.me/theorems/e02d0e78-8882-5c90-9e57-43acbabe029b
-- title:
--   Green Bridge: root unit
-- statement:
--   The Green Bridge construction uses the root unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean#L197-L205

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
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
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.GreenBridge.root_unit {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P) {x : Fbar g} (hx : aeval x P = 0) :
    x ^ (g ^ d - 1) = 1 := by sorry
