-- Prove2me | Theorems.hex_e6.hex_14.Thm_GlobalTheory_IdTorusCent_comm_block
-- name    : GlobalTheory.IdTorusCent.comm_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:17:03.631309+00:00
-- url     : https://prove2.me/theorems/e61453d7-d21d-551b-90e1-56b8932e14c5
-- title:
--   Id Torus Cent: comm block
-- statement:
--   The Id Torus Cent construction uses the comm block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusInLeviParabolic.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusInLeviParabolic.lean#L24-L54

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
import Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementPreservesWittColumnSpanStatement
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnFormStatement
import Definitions.hex_89.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IdTorusCent
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.IdTorusCent.comm_block (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {S : Finset (Fin r)}
    (hS : ∀ k ∈ S, ∀ i, i ≤ k → i ∈ S) {g : GAd σ J} (hg : g ∈ levi σ J X Y S) (d : Fin r → AF F ⊗[F] E)
    (hd : ∀ k ∉ S, d k = 0) :
    (matHom _ σ J g).1 * (adMat F X * diagonal d * adMat F (cT (σ : E →+* E) Y * J)) =
      adMat F X * diagonal d * adMat F (cT (σ : E →+* E) Y * J) * (matHom _ σ J g).1 := by sorry
