-- Prove2me | Theorems.hex_f3.hex_4b.Thm_GlobalTheory_StabUnfold_conj_stab_and_cong_of_split
-- name    : GlobalTheory.StabUnfold.conj_stab_and_cong_of_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:18:43.264314+00:00
-- url     : https://prove2.me/theorems/f34b97be-31e7-5e48-8651-3afa96562f4e
-- title:
--   Stab Unfold: conj stab and cong of split
-- statement:
--   The Stab Unfold construction uses the conj stab and cong of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemCongruenceLevelIffOrthEmbedding.lean#L34-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemCongruenceLevelIffOrthEmbedding.lean#L34-L105

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualOfAnisotropicOrthogonal
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_26.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemCongruenceLevelIffOrthEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabUnfold

theorem GlobalTheory.StabUnfold.conj_stab_and_cong_of_split {R : Type} [CommRing R] (S : Subring R) {n m : ℕ}
    (L : Submodule S (Fin n → R)) (L' : Submodule S (Fin m → R))
    (X Xi G : Matrix (Fin n) (Fin n) R) (g : Matrix (Fin m) (Fin m) R)
    (x u : Fin n → R) (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R)
    (hX : X * Xi = 1) (hXi : Xi * X = 1)
    (h1 : A' * A = 1) (h2 : A' *ᵥ x = 0) (h3 : u ᵥ* A = 0) (h4 : u ⬝ᵥ x = 1)
    (h5 : vecMulVec x u + A * A' = 1)
    (hL : ∀ z, Xi *ᵥ z ∈ L ↔ ∃ a ∈ S, ∃ w ∈ L', z = a • x + A *ᵥ w)
    (hGx : G *ᵥ x = x) (hGA : G * A = A * g) :
    ((∀ w, w ∈ L' ↔ g *ᵥ w ∈ L') ↔ ∀ y, y ∈ L ↔ (Xi * G * X) *ᵥ y ∈ L) ∧
      ∀ c : R, (∀ w ∈ L', ∃ w' ∈ L', (g - 1) *ᵥ w = c • w') ↔
        ∀ y ∈ L, ∃ z ∈ L, (Xi * G * X - 1) *ᵥ y = c • z := by sorry
