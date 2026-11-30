-- Prove2me | Theorems.hex_f6.hex_5d.Thm_GlobalTheory_HenselSU_mul_entries_mul
-- name    : GlobalTheory.HenselSU.mul_entries_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:25.755878+00:00
-- url     : https://prove2.me/theorems/f65de177-58c9-5dbe-907b-e6a85618131b
-- title:
--   Hensel SU: mul entries mul
-- statement:
--   The Hensel SU construction uses the mul entries mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L20-L22

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HenselSU.mul_entries_mul {J K : Ideal R} (A B : Matrix n n R)
    (hA : ∀ a b, A a b ∈ J) (hB : ∀ a b, B a b ∈ K) : ∀ a b, (A * B) a b ∈ J * K := by sorry
