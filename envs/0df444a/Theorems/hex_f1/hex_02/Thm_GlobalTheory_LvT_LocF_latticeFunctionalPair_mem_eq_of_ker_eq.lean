-- Prove2me | Theorems.hex_f1.hex_02.Thm_GlobalTheory_LvT_LocF_latticeFunctionalPair_mem_eq_of_ker_eq
-- name    : GlobalTheory.LvT.LocF.latticeFunctionalPair_mem_eq_of_ker_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:59:37.256862+00:00
-- url     : https://prove2.me/theorems/f10288fc-785d-5a74-9373-d3a7d13f468e
-- title:
--   Loc F: lattice Functional Pair mem eq of ker eq
-- statement:
--   The Loc F construction uses the lattice Functional Pair mem eq of ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L77-L89

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.LocF.latticeFunctionalPair_mem_eq_of_ker_eq (p p' : PP Lc n) (hk : p.ker = p'.ker) {e : Fin n → Lc.K} (he : p.1.f e = 1)
    (he' : p'.1.f e = 1) (y : Fin n → Lc.K) (hy : y ∈ p.1.L) : y ∈ p'.1.L ∧ p.1.f y = p'.1.f y := by sorry
