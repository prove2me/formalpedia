-- Prove2me | Theorems.hex_e3.hex_43.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mem_minParOne_of
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.mem_minParOne_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:28:27.504788+00:00
-- url     : https://prove2.me/theorems/e343d139-7958-5697-a22b-85c6fcf5d72e
-- title:
--   Levi: mem min Par One of
-- statement:
--   The Levi construction uses the mem min Par One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L562-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L562-L576

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_7b.hex_53.Thm_PositivityTheory_ThKEst_Sieg_yx_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' yx_eq_one)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (h : Fr (sigR (AF F) σ) (JR (F := F) (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))

theorem GlobalTheory.CompanionTheory.RedCov.Levi.mem_minParOne_of {p : GAd σ J} {u : (AF F ⊗[F] E)ˣ} (hu : GlobalTheory.Doubling.absE F E u = 1)
    {c : Matrix (Fin 1) (Fin r) (AF F ⊗[F] E)} {B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)} (hB : B.BlockTriangular id)
    (hdg : ∀ i, ∃ v : (AF F ⊗[F] E)ˣ, B i i = v ∧ GlobalTheory.Doubling.absE F E v = 1)
    (e1 : (matHom _ σ J p).1 * adMat F (hd X) = (u : AF F ⊗[F] E) • adMat F (hd X))
    (e2 : (matHom _ σ J p).1 * adMat F (tl X) = adMat F (hd X) * c + adMat F (tl X) * B) :
    p ∈ minParOne σ J X := by sorry
