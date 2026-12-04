-- Prove2me | Theorems.hex_f9.hex_29.Thm_GlobalTheory_DetSelfDual_detLat_mul_conj
-- name    : GlobalTheory.DetSelfDual.detLat_mul_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:13.174153+00:00
-- url     : https://prove2.me/theorems/f92980c0-a864-5960-9b6f-e47f53416dc7
-- title:
--   Det Self Dual: det Lat mul conj
-- statement:
--   The Det Self Dual construction uses the det Lat mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L181-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L181-L216

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.DetSelfDual.detLat_mul_conj (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
    (N : Submodule (𝓞 E) (Sp E n)) (hN : IsSdLat N) :
    ∃ J : Submodule (𝓞 E) E, (∀ x, x ∈ J ↔ star x ∈ detLat N) ∧ detLat N * J = 1 := by sorry
