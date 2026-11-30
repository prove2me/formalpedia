-- Prove2me | Theorems.hex_e8.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_exists_pow_smul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.exists_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:03.256599+00:00
-- url     : https://prove2.me/theorems/e89f9ab8-d0cb-5fc6-aeec-9efff112a2a3
-- title:
--   Fun Alg: exists pow smul mem
-- statement:
--   The Fun Alg construction uses the exists pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L97-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L97-L131

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.exists_pow_smul_mem [IsDomain R] [Finite T] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A) (n : R)
    (hn : ∀ x : omega A, n • x = 0) : ∃ k : ℕ, ∀ f : T → R, n ^ k • f ∈ A := by sorry
