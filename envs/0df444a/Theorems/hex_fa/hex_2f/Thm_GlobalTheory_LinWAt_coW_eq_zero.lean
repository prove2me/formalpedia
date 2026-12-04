-- Prove2me | Theorems.hex_fa.hex_2f.Thm_GlobalTheory_LinWAt_coW_eq_zero
-- name    : GlobalTheory.LinWAt.coW_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:06:38.887103+00:00
-- url     : https://prove2.me/theorems/fa2fb2a4-aa0c-5eaa-a199-9aebaf9620b8
-- title:
--   Lin WAt: co W eq zero
-- statement:
--   The Lin WAt construction uses the co W eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoWEqZero.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoWEqZero.lean#L17-L19

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoWEqZero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.LinWAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}

theorem GlobalTheory.LinWAt.coW_eq_zero (G : Geo σ a a') {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F} (t : E →ₐ[F] Fv F v)
    (u : Matrix (Fin a) (Fin (a + a')) (AE F E)) (h : u.map (piW (t.comp σ)) = 0) : coW G t u = 0 := by sorry
