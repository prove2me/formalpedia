-- Prove2me | Theorems.hex_e2.hex_bb.Thm_P2M_GlobalTheory_MemLoc__C_root_of_unity_0290e09fde21
-- name    : P2M_GlobalTheory_MemLoc__C_root_of_unity_0290e09fde21
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:02.83798+00:00
-- url     : https://prove2.me/theorems/e2bb7a5c-aedd-53d7-8a1e-bc5a8011a269
-- title:
--   P2 M Global Theory Mem Loc  C root of unity 0290e09fde21: P2 M Global Theory Mem Loc  C root of unity 0290e09fde21
-- statement:
--   The P2 M Global Theory Mem Loc  C root of unity 0290e09fde21 construction uses the P2 M Global Theory Mem Loc  C root of unity 0290e09fde21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprime.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprime.lean#L12-L21

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_77.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc__C_root_of_unity_0290e09fde21 {m n : ℕ} {g : GQ l} (hm : 0 < m) (hg : ∀ x : Om l, x ^ m = 1 → g x = x ^ n)
    {x : ℂ_[l]} (hx : x ^ m = 1) : Per.σC g x = x ^ n := by sorry

alias «GlobalTheory».«MemLoc».«σC_root_of_unity» := P2M_GlobalTheory_MemLoc__C_root_of_unity_0290e09fde21
