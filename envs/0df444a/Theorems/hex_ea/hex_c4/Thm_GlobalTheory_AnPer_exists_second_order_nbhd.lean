-- Prove2me | Theorems.hex_ea.hex_c4.Thm_GlobalTheory_AnPer_exists_second_order_nbhd
-- name    : GlobalTheory.AnPer.exists_second_order_nbhd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:48:49.917261+00:00
-- url     : https://prove2.me/theorems/eac4eb20-2170-45ab-a482-d804f1bd4666
-- title:
--   An Per: exists second order nbhd
-- statement:
--   The An Per construction uses the exists second order nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhd.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondOrderNbhd.lean#L27-L43

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivationsStatement
import Definitions.hex_c5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCoordinatePartialDerivationCommStatement
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhd
import Theorems.hex_5f.hex_35.Thm_GlobalTheory_SecondOrderNbhd_exists_second_order_nbhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.AnPer

theorem GlobalTheory.AnPer.exists_second_order_nbhd : ∀ (I : Type) [Fintype I] (g : ℕ) (Λ : Type) [AddCommGroup Λ] (F : Fam I g Λ) (K : Charts F) (k : K.K) (a b : Fin g), ∃ (T : K.Obj) (φ₀ φ₁ φ₂ φ₃ : K.triv k ⟶ T) (e₁ e₂ : T.C), φ₀.deg = 0 ∧ φ₁.deg = 0 ∧ φ₂.deg = 0 ∧ φ₃.deg = 0 ∧ e₁ ∈ T.J ∧ e₂ ∈ T.J ∧ e₁ * e₁ = 0 ∧ e₂ * e₂ = 0 ∧ (∀ x : Hol (K.W k), φ₁.φ x = φ₀.φ x + φ₀.φ (dw a x) * e₁) ∧ (∀ x : Hol (K.W k), φ₂.φ x = φ₀.φ x + φ₀.φ (dw b x) * e₂) ∧ (∀ x : Hol (K.W k), φ₃.φ x = φ₁.φ x + φ₁.φ (dw b x) * e₂) ∧ (∀ x : Hol (K.W k), φ₃.φ x = φ₂.φ x + φ₂.φ (dw a x) * e₁) ∧ ∀ x : Hol (K.W k), φ₀.φ x * e₁ * e₂ = 0 → x = 0 := by sorry
