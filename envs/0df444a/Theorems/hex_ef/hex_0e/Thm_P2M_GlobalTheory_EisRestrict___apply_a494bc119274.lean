-- Prove2me | Theorems.hex_ef.hex_0e.Thm_P2M_GlobalTheory_EisRestrict___apply_a494bc119274
-- name    : P2M_GlobalTheory_EisRestrict___apply_a494bc119274
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:45.012999+00:00
-- url     : https://prove2.me/theorems/ef0eb16d-68ba-58b7-986f-2ecdae7a7b2a
-- title:
--   P2 M Global Theory Eis Restrict   apply a494bc119274: P2 M Global Theory Eis Restrict   apply a494bc119274
-- statement:
--   The P2 M Global Theory Eis Restrict   apply a494bc119274 construction uses the P2 M Global Theory Eis Restrict   apply a494bc119274 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L58-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)

theorem P2M_GlobalTheory_EisRestrict___apply_a494bc119274 (u : Fin (dim σ J X Y) → E) : ι σ J X Y u = P σ J X Y *ᵥ u := by sorry

alias «GlobalTheory».«EisRestrict».«ι_apply» := P2M_GlobalTheory_EisRestrict___apply_a494bc119274
