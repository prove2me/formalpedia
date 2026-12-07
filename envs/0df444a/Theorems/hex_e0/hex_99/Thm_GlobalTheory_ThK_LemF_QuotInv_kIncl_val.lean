-- Prove2me | Theorems.hex_e0.hex_99.Thm_GlobalTheory_ThK_LemF_QuotInv_kIncl_val
-- name    : GlobalTheory.ThK.LemF.QuotInv.kIncl_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:35.083291+00:00
-- url     : https://prove2.me/theorems/e0990eaf-89bd-5e9f-89ec-39a84dc16679
-- title:
--   Quot Inv: k Incl val
-- statement:
--   The Quot Inv construction uses the k Incl val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsPowApply.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsPowApply.lean#L39-L40

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [Zero R] {n : ℕ}

theorem GlobalTheory.ThK.LemF.QuotInv.kIncl_val {X : Spc F E n} (K : Subgroup (UA σ X.J)) (ev : AF F → R) (k : KAt K ev) :
    (kIncl K ev k).1 = k.1 := by sorry

attribute [defeq] GlobalTheory.ThK.LemF.QuotInv.kIncl_val
