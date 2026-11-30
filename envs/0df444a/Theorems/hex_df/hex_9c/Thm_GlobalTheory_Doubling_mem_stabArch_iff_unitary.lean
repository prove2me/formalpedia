-- Prove2me | Theorems.hex_df.hex_9c.Thm_GlobalTheory_Doubling_mem_stabArch_iff_unitary
-- name    : GlobalTheory.Doubling.mem_stabArch_iff_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:10:13.466628+00:00
-- url     : https://prove2.me/theorems/df9cb572-9711-5558-b31d-d95b022f467d
-- title:
--   Doubling: mem stab Arch iff unitary
-- statement:
--   The Doubling construction uses the mem stab Arch iff unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L174-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L174-L186

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {w : InfinitePlace F}

theorem GlobalTheory.Doubling.mem_stabArch_iff_unitary (h : IsCMExt F E σ) (τ : EmbOver E w) (J : Matrix (Fin n) (Fin n) E)
    (a : GL (Fin n) (AF F ⊗[F] E)) (g : GAd σ J) :
    projArch σ J w g ∈ stabArch σ J w (bc (compInf F E w) a) ↔
      (((a⁻¹).1.map (compInf F E w)).map (infEmb τ) * infMat σ J (infProj τ) g *
        (a.1.map (compInf F E w)).map (infEmb τ))ᴴ *
      (((a⁻¹).1.map (compInf F E w)).map (infEmb τ) * infMat σ J (infProj τ) g *
        (a.1.map (compInf F E w)).map (infEmb τ)) = 1 := by sorry
