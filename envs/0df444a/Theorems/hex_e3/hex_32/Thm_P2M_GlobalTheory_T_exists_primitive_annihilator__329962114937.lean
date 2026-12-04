-- Prove2me | Theorems.hex_e3.hex_32.Thm_P2M_GlobalTheory_T_exists_primitive_annihilator__329962114937
-- name    : P2M_GlobalTheory_T_exists_primitive_annihilator__329962114937
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:37:56.908063+00:00
-- url     : https://prove2.me/theorems/e332700f-63d3-5b6a-a524-4e79c3db410b
-- title:
--   P2 M Global Theory T exists primitive annihilator  329962114937: P2 M Global Theory T exists primitive annihilator  329962114937
-- statement:
--   The P2 M Global Theory T exists primitive annihilator  329962114937 construction uses the P2 M Global Theory T exists primitive annihilator  329962114937 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilatorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilatorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator
import Mathlib
import Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_primitive_annihilator__329962114937 : ∀ (F : Type) [Field F] [NumberField F] (W Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : W →+* Ω), Function.Injective f → ∀ (n : ℕ) (M : 𝓞 F →+* Matrix (Fin n) (Fin n) W) (σ : 𝓞 F →+* Ω), (∀ c : Fin n → Ω, (∀ a, ((M a).map f).mulVec c = σ a • c) → c = 0) → ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι ℤ (𝓞 F)), ∃ w : ι → W, (∃ i, IsUnit (w i)) ∧ ∑ i, w i • M (b i) = 0 := by sorry

alias «GlobalTheory».«T».«exists_primitive_annihilator'» := P2M_GlobalTheory_T_exists_primitive_annihilator__329962114937
