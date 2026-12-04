-- Prove2me | Theorems.hex_f5.hex_b3.Thm_GlobalTheory_KummerUnram_etale_adjoinRoot_pow_sub
-- name    : GlobalTheory.KummerUnram.etale_adjoinRoot_pow_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:32:13.269413+00:00
-- url     : https://prove2.me/theorems/f5b39060-ba21-5c42-856a-908c1fabaae6
-- title:
--   Kummer Unram: etale adjoin Root pow sub
-- statement:
--   The Kummer Unram construction uses the etale adjoin Root pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedDvrAdjoiningUnitRoots.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedDvrAdjoiningUnitRoots.lean#L8-L28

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

theorem GlobalTheory.KummerUnram.etale_adjoinRoot_pow_sub {R : Type} [CommRing R] [Nontrivial R] {k : ℕ} (hk : IsUnit (k : R)) (u : Rˣ) :
    Algebra.Etale R (AdjoinRoot (X ^ k - C (u : R))) := by sorry
