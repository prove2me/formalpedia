-- Prove2me | Theorems.hex_ea.hex_d2.Thm_GlobalTheory_IwEmb_isClosed_unipMat
-- name    : GlobalTheory.IwEmb.isClosed_unipMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:03.936999+00:00
-- url     : https://prove2.me/theorems/ead2fc5a-5fd5-57e5-a64c-d4f2f65f6631
-- title:
--   Iw Emb: is Closed unip Mat
-- statement:
--   The Iw Emb construction uses the is Closed unip Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L205-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L205-L220

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem Topology
variable {R0 A : Type} [CommRing R0] [CommRing A] [Algebra R0 A] [TopologicalSpace A] [IsTopologicalRing A]
  {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A} {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
variable [T2Space A]

theorem GlobalTheory.IwEmb.isClosed_unipMat (hQP : Q * frame x y ι = 1) :
    IsClosed {X : Matrix (Fin (b + 2)) (Fin (b + 2)) A | IsUnipMat x ι X} := by sorry
