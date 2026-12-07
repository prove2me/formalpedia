-- Prove2me | Theorems.hex_e1.hex_7c.Thm_GlobalTheory_DblDatum_StabDec_exists_kInf_mul_fin
-- name    : GlobalTheory.DblDatum.StabDec.exists_kInf_mul_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:35.606485+00:00
-- url     : https://prove2.me/theorems/e17c1e89-fd20-51eb-88d7-f4a3bb3044db
-- title:
--   Stab Dec: exists k Inf mul fin
-- statement:
--   The Stab Dec construction uses the exists k Inf mul fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabiliserArchFiniteDecomposition.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabiliserArchFiniteDecomposition.lean#L42-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_42.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecomposition
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblDatum GlobalTheory.DblDatum.StabDec
open GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DblDatum.StabDec.exists_kInf_mul_fin (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (X : Spc F E n) (K : Subgroup (UA σ X.J)) (hK : IsStab B K) :
    ∀ k ∈ K, ∃ a ∈ KInf σ X B.emb, ∃ f ∈ K, f ∈ UAt σ X (sndA F) ∧ k = a * f := by sorry
