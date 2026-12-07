-- Prove2me | Theorems.hex_db.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_mul_disj_29a671aa29ec
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_mul_disj_29a671aa29ec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:03.117256+00:00
-- url     : https://prove2.me/theorems/dbcd222c-b991-5ac1-b276-a453423d0ae7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block Diag mul disj 29a671aa29ec: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block Diag mul disj 29a671aa29ec
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block Diag mul disj 29a671aa29ec construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block Diag mul disj 29a671aa29ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L70-L77

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_mul_disj_29a671aa29ec {B B' : Set (Fin r)} (h : Disjoint B B') : _root_.GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.blockDiag (E := E) B * _root_.GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.blockDiag B' = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«blockDiag_mul_disj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_mul_disj_29a671aa29ec
