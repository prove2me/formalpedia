-- Prove2me | Theorems.hex_dd.hex_78.Thm_GlobalTheory_ThKUTrCont_exists_nat_mul_mem
-- name    : GlobalTheory.ThKUTrCont.exists_nat_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:16:29.555578+00:00
-- url     : https://prove2.me/theorems/dd788cd3-0159-5f25-adf6-4084fb7810af
-- title:
--   Th KUTr Cont: exists nat mul mem
-- statement:
--   The Th KUTr Cont construction uses the exists nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L30-L35

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
import Theorems.hex_91.hex_ca.Thm_GlobalTheory_NatMulMemUnitaryExistence_exists_nat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.S

theorem GlobalTheory.ThKUTrCont.exists_nat_mul_mem (x : E ⊗[F] Formalism.MainNotions.S.Af F) : ∃ N : ℕ, 1 ≤ N ∧ (N : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E := by sorry
