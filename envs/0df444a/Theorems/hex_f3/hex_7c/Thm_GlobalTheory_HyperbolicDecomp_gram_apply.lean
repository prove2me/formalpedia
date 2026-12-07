-- Prove2me | Theorems.hex_f3.hex_7c.Thm_GlobalTheory_HyperbolicDecomp_gram_apply
-- name    : GlobalTheory.HyperbolicDecomp.gram_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:19.917012+00:00
-- url     : https://prove2.me/theorems/f37cb77c-8634-5164-98bf-544860a7491f
-- title:
--   Hyperbolic Decomp: gram apply
-- statement:
--   The Hyperbolic Decomp construction uses the gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTorusHyperbolicPair.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTorusHyperbolicPair.lean#L17-L22

import Mathlib
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPair
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.HyperbolicDecomp
open GlobalTheory.LeviTorusExists
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.HyperbolicDecomp.gram_apply (c : R →+* R) (j : Matrix (Fin d) (Fin d) R) {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix (Fin d) m R) (B : Matrix (Fin d) n R) (a : m) (b : n) :
    (Aᵀ * j * B.map c) a b = sesq c j (fun i => A i a) (fun i => B i b) := by sorry
