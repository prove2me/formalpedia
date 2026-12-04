-- Prove2me | Theorems.hex_e3.hex_36.Thm_GlobalTheory_DetSelfDual_det_mem_detLat
-- name    : GlobalTheory.DetSelfDual.det_mem_detLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:30.381169+00:00
-- url     : https://prove2.me/theorems/e336499b-4c33-5ca6-be96-662d91d3c0f6
-- title:
--   Det Self Dual: det mem det Lat
-- statement:
--   The Det Self Dual construction uses the det mem det Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L33-L35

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

theorem GlobalTheory.DetSelfDual.det_mem_detLat {N : Submodule (𝓞 E) (Sp E n)} {A : Matrix (Fin n) (Fin n) E}
    (h : ∀ j, A.col j ∈ N) : A.det ∈ detLat N := by sorry
