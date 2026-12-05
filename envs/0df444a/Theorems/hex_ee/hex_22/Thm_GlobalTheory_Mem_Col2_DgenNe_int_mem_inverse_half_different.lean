-- Prove2me | Theorems.hex_ee.hex_22.Thm_GlobalTheory_Mem_Col2_DgenNe_int_mem_inverse_half_different
-- name    : GlobalTheory.Mem.Col2.DgenNe.int_mem_inverse_half_different
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:09.381929+00:00
-- url     : https://prove2.me/theorems/ee2237f6-1bed-585f-8868-eb8de6b03a71
-- title:
--   Dgen Ne: int mem inverse half different
-- statement:
--   The Dgen Ne construction uses the int mem inverse half different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntMemInverseHalfDifferent.lean#L24-L36

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DgenNe

theorem GlobalTheory.Mem.Col2.DgenNe.int_mem_inverse_half_different {R : Ranks} (H : Host R) (t : 𝓞 H.E) :
    ((t : H.E)) ∈ (H.AA0 : Submodule (𝓞 H.E) H.E) := by sorry
