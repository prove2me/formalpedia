-- Prove2me | Theorems.hex_fb.hex_cc.Thm_GlobalTheory_InertNbr_int_mulVec
-- name    : GlobalTheory.InertNbr.int_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:15:58.555549+00:00
-- url     : https://prove2.me/theorems/fbcce2a3-28c4-524b-a6eb-4f91230c20cb
-- title:
--   Inert Nbr: int mul Vec
-- statement:
--   The Inert Nbr construction uses the int mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L16-L18

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.InertNbr.int_mulVec (S : Subring R) {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j, M i j ∈ S) {z : Fin n → R}
    (hz : ∀ i, z i ∈ S) (i : Fin n) : (M *ᵥ z) i ∈ S := by sorry
