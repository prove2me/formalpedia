-- Prove2me | Theorems.hex_f3.hex_d7.Thm_P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
-- name    : P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:04.450601+00:00
-- url     : https://prove2.me/theorems/f3d78b29-6d8f-405a-bdd9-9c2a84e53604
-- title:
--   P2 M Global Theory Modular Lattice add mem  f2c84bc6e1e5: P2 M Global Theory Modular Lattice add mem  f2c84bc6e1e5
-- statement:
--   The P2 M Global Theory Modular Lattice add mem  f2c84bc6e1e5 construction uses the P2 M Global Theory Modular Lattice add mem  f2c84bc6e1e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L200-L201

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5 (A : FractionalIdeal (𝓞 E)⁰ E) {z w : E} (hz : z ∈ A) (hw : w ∈ A) : z + w ∈ A := by sorry

alias «GlobalTheory».«ModularLattice».«add_mem'» := P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
