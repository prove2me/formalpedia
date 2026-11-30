-- Prove2me | Theorems.hex_f4.hex_74.Thm_GlobalTheory_CMNorm_map_smul_of_iota
-- name    : GlobalTheory.CMNorm.map_smul_of_iota
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:52:42.384344+00:00
-- url     : https://prove2.me/theorems/f4743f33-ceb7-42f4-9c43-9552ab5e1d20
-- title:
--   CMNorm: map smul of iota
-- statement:
--   The CMNorm construction uses the map smul of iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L21-L28

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.map_smul_of_iota (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤)
    {X Y : Type} [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module A Y] [Module R Y] [IsScalarTower A R Y]
    (F : X →ₗ[A] Y) (hF : ∀ a x, F (ι a • x) = ι a • F x) (r : R) (x : X) :
    F (r • x) = r • F x := by sorry
