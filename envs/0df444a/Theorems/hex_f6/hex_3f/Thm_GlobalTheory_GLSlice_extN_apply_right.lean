-- Prove2me | Theorems.hex_f6.hex_3f.Thm_GlobalTheory_GLSlice_extN_apply_right
-- name    : GlobalTheory.GLSlice.extN_apply_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:23.096478+00:00
-- url     : https://prove2.me/theorems/f63f1f79-69c6-58dd-beed-2456acc8e5b0
-- title:
--   GLSlice: ext N apply right
-- statement:
--   The GLSlice construction uses the ext N apply right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L51-L53

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {R S : Type} [CommRing R] [CommRing S] {a b : ℕ}

theorem GlobalTheory.GLSlice.extN_apply_right (f : Fin b ↪ Fin a) (X : Matrix (Fin b) (Fin b) R) (i : Fin a) {j : Fin a}
    (hj : ∀ p, f p ≠ j) : extN R f X i j = 0 := by sorry
