-- Prove2me | Theorems.hex_f0.hex_fd.Thm_P2M_GlobalTheory_TorsionForm_TranslInv_per_add__f7f27249e045
-- name    : P2M_GlobalTheory_TorsionForm_TranslInv_per_add__f7f27249e045
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:11.907236+00:00
-- url     : https://prove2.me/theorems/f0fd2fba-43c1-4a78-8f23-5a8cfda555c9
-- title:
--   P2 M Global Theory Torsion Form Transl Inv per add  f7f27249e045: P2 M Global Theory Torsion Form Transl Inv per add  f7f27249e045
-- statement:
--   The P2 M Global Theory Torsion Form Transl Inv per add  f7f27249e045 construction uses the P2 M Global Theory Torsion Form Transl Inv per add  f7f27249e045 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L18-L22

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
import Theorems.hex_49.hex_f0.Thm_P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem P2M_GlobalTheory_TorsionForm_TranslInv_per_add__f7f27249e045 (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) : per τ (x + y) = per τ x + per τ y := by sorry

alias «GlobalTheory».«TorsionForm».«TranslInv».«per_add'» := P2M_GlobalTheory_TorsionForm_TranslInv_per_add__f7f27249e045
