-- Prove2me | Theorems.hex_ea.hex_2c.Thm_GlobalTheory_LoopC_RowSplit_exists_split
-- name    : GlobalTheory.LoopC.RowSplit.exists_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:16.131227+00:00
-- url     : https://prove2.me/theorems/ea2c4baf-ed92-5cc7-aa14-801cdec774a0
-- title:
--   Row Split: exists split
-- statement:
--   The Row Split construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameFixingIsometrySplitRowLattice.lean#L353-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameFixingIsometrySplitRowLattice.lean#L353-L426

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}

theorem GlobalTheory.LoopC.RowSplit.exists_split (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) {e f : Fin r → S.V} (h : IsHyp e f) {z : S.V}
    (hez : ∀ a, S.hT (e a) z = 0) (hfz : ∀ a, S.hT (f a) z = 0)
    {B : Fin r → FI E} (h0 : ∀ a, B a ≠ 0) (hB : ∀ a, StarStable (B a))
    {Λ : Submodule (𝓞 E) S.V} (hl : Submodule.IsLattice E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hz : z ∈ Λ)
    (hX : Λ ⊓ toO S (Submodule.span E (Set.range e)) = idSpan (fun a => (B a)⁻¹) e)
    (hprim : ∀ (c : E), ∀ x ∈ Submodule.span E (Set.range e), x + c • z ∈ Λ → ∃ o : 𝓞 E, (o : E) = c) :
    ∃ n : S.V ≃ₗ[E] S.V, n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ a, n (e a) = e a) ∧ n z = z ∧
      (∀ x ∈ orth S (Submodule.span E (Set.range e)), n x - x ∈ Submodule.span E (Set.range e)) ∧
      Formalism.HermitianLatticesTheory.gmap n Λ = idSpan (fun a => (B a)⁻¹) e ⊔
        (Formalism.HermitianLatticesTheory.gmap n Λ ⊓ toO S (orth S (Submodule.span E (Set.range e ∪ Set.range f)))) ⊔ idSpan B f := by sorry
