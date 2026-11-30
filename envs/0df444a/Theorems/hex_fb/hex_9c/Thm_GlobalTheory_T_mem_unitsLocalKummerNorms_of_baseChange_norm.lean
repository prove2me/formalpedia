-- Prove2me | Theorems.hex_fb.hex_9c.Thm_GlobalTheory_T_mem_unitsLocalKummerNorms_of_baseChange_norm
-- name    : GlobalTheory.T.mem_unitsLocalKummerNorms_of_baseChange_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:35:02.059965+00:00
-- url     : https://prove2.me/theorems/fb9c45f7-5575-4caf-b360-da219f89cdf2
-- title:
--   T: mem units Local Kummer Norms of base Change norm
-- statement:
--   The T construction uses the mem units Local Kummer Norms of base Change norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemUnitsLocalKummerNormsOfBaseChangeNormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemUnitsLocalKummerNormsOfBaseChangeNormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_96.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemUnitsLocalKummerNormsOfBaseChangeNorm
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemUnitsLocalKummerNormsOfBaseChangeNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_unitsLocalKummerNorms_of_baseChange_norm : ∀ (p : ℕ) (F E L : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [Field L] [Algebra F L] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ x : Fˣ, TNorm F E L (x : F) → x ∈ kNorm p (algebraMap F L) δ := by sorry
