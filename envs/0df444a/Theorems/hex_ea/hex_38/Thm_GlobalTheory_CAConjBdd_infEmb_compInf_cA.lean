-- Prove2me | Theorems.hex_ea.hex_38.Thm_GlobalTheory_CAConjBdd_infEmb_compInf_cA
-- name    : GlobalTheory.CAConjBdd.infEmb_compInf_cA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:57:28.673895+00:00
-- url     : https://prove2.me/theorems/ea380be3-f824-5481-9fe0-210c3436cac8
-- title:
--   CAConj Bdd: inf Emb comp Inf c A
-- statement:
--   The CAConj Bdd construction uses the inf Emb comp Inf c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L23-L28

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.CAConjBdd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CAConjBdd.infEmb_compInf_cA (σ : E →ₐ[F] E) (w : InfinitePlace F) (τ : EmbOver E w) (z : AE F E) :
    infEmb τ (compInf F E w (cA σ z)) = infEmb (embComp σ τ) (compInf F E w z) := by sorry
