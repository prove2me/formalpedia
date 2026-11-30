-- Prove2me | Theorems.hex_f3.hex_6d.Thm_GlobalTheory_BranchTop_supp_kc
-- name    : GlobalTheory.BranchTop.supp_kc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:07:29.638461+00:00
-- url     : https://prove2.me/theorems/f36d0ae7-305f-4647-9c86-4026802e3be9
-- title:
--   Branch Top: supp kc
-- statement:
--   The Branch Top construction uses the supp kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L45-L47

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}

theorem GlobalTheory.BranchTop.supp_kc {P : Ix R S → Ix R S → Prop} (hP : ∀ a b, P a b → sameBlock a b) {X : Mat R S}
    (hX : Supp P X) : IsKC X := by sorry
