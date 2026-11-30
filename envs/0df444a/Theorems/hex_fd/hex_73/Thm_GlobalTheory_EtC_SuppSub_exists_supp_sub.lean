-- Prove2me | Theorems.hex_fd.hex_73.Thm_GlobalTheory_EtC_SuppSub_exists_supp_sub
-- name    : GlobalTheory.EtC.SuppSub.exists_supp_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:17:22.411136+00:00
-- url     : https://prove2.me/theorems/fd731dff-5ff6-5b46-a46c-d3ff05b961e1
-- title:
--   Supp Sub: exists supp sub
-- statement:
--   The Supp Sub construction uses the exists supp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSuppSub.lean#L149-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSuppSub.lean#L149-L159

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppSub
variable {R : Type} [CommRing R] (Z : Scheme.{0} → Prop) (hZ : ∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V)

theorem GlobalTheory.EtC.SuppSub.exists_supp_sub : ∀ (R : Type) [CommRing R] (C : Cx R) (Z : Scheme.{0} → Prop), (∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V) → ∃ (D : Cx R) (ι : D ⟶ C), (∀ n U, Function.Injective (Sec.map (ι.f n) (U := U))) ∧ ∀ n U (a : Sec (C.X n) U), (∃ b, Sec.map (ι.f n) b = a) ↔ Loc U fun V g => Z V ∨ Sec.res g a = 0 := by sorry
