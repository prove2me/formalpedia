-- Prove2me | Theorems.hex_e6.hex_f3.Thm_GlobalTheory_FinLatF_fin_smul_mtF_sub_one
-- name    : GlobalTheory.FinLatF.fin_smul_mtF_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:41:12.668706+00:00
-- url     : https://prove2.me/theorems/e6f38a96-6439-5529-8492-301d94cd2815
-- title:
--   Fin Lat F: fin smul mt F sub one
-- statement:
--   The Fin Lat F construction uses the fin smul mt F sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerRepTrivialRealPoints.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerRepTrivialRealPoints.lean#L28-L36

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_46.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepTrivialRealPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}

theorem GlobalTheory.FinLatF.fin_smul_mtF_sub_one {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g : GAF σ J}
    (hg : g ∈ GlobalTheory.WeilPartsF.GinfCF σ J) : pairA F 0 1 • (mtF σ J g - 1) = 0 := by sorry
