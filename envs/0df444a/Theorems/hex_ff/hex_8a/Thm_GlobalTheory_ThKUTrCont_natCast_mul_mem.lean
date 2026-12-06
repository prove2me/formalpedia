-- Prove2me | Theorems.hex_ff.hex_8a.Thm_GlobalTheory_ThKUTrCont_natCast_mul_mem
-- name    : GlobalTheory.ThKUTrCont.natCast_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:16:48.806343+00:00
-- url     : https://prove2.me/theorems/ff8ae67d-61cd-52d3-8840-e86715aa1b23
-- title:
--   Th KUTr Cont: nat Cast mul mem
-- statement:
--   The Th KUTr Cont construction uses the nat Cast mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L38-L41

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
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

theorem GlobalTheory.ThKUTrCont.natCast_mul_mem {N : ℕ} (K : ℕ) {x : E ⊗[F] Formalism.MainNotions.S.Af F} (h : (N : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E) :
    ((K * N : ℕ) : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E := by sorry
