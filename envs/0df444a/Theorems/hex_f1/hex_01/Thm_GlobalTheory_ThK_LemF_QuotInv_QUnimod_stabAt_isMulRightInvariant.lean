-- Prove2me | Theorems.hex_f1.hex_01.Thm_GlobalTheory_ThK_LemF_QuotInv_QUnimod_stabAt_isMulRightInvariant
-- name    : GlobalTheory.ThK.LemF.QuotInv.QUnimod.stabAt_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:50.524228+00:00
-- url     : https://prove2.me/theorems/f1012199-9487-511b-8218-de136a751a58
-- title:
--   QUnimod: stab At is Mul Right Invariant
-- statement:
--   The QUnimod construction uses the stab At is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerHaarRightInvariant.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerHaarRightInvariant.lean#L17-L37

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_2a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVectorStatement
import Definitions.hex_da.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotientStatement
import Definitions.hex_33.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotientSecondStatement
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.QUnimod

theorem GlobalTheory.ThK.LemF.QuotInv.QUnimod.stabAt_isMulRightInvariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ μ : Measure (stabAt σ G.V (evFin F v) H.x), μ.IsHaarMeasure → μ.IsMulRightInvariant := by sorry
