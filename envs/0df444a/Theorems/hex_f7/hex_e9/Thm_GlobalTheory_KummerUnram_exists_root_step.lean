-- Prove2me | Theorems.hex_f7.hex_e9.Thm_GlobalTheory_KummerUnram_exists_root_step
-- name    : GlobalTheory.KummerUnram.exists_root_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:54.303321+00:00
-- url     : https://prove2.me/theorems/f7e93022-f082-5522-89a4-c66b22704fdd
-- title:
--   Kummer Unram: exists root step
-- statement:
--   The Kummer Unram construction uses the exists root step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedDvrAdjoiningUnitRoots.lean#L34-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedDvrAdjoiningUnitRoots.lean#L34-L66

import Mathlib
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_e9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedDvrAdjoiningUnitRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KummerUnram

theorem GlobalTheory.KummerUnram.exists_root_step {F : Type} [Field F] [IsAlgClosed F] (T : Subring F)
    [IsDiscreteValuationRing T] {k : ℕ} (hk : IsUnit (k : T)) (u : Tˣ)
    (ub : AlgebraicClosure (ResidueField T)) (hub : ub ^ k = algebraMap _ _ (residue T u)) :
    ∃ T' : Subring F, UnramSub T.subtype T' ∧ ∃ y ∈ T', y ^ k = ((u : T) : F) ∧
      ∀ n : ℕ, ub ^ n ≠ 1 → y ^ n ≠ 1 := by sorry
