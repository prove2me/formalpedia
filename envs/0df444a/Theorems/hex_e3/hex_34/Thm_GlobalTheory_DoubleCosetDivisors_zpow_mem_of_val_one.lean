-- Prove2me | Theorems.hex_e3.hex_34.Thm_GlobalTheory_DoubleCosetDivisors_zpow_mem_of_val_one
-- name    : GlobalTheory.DoubleCosetDivisors.zpow_mem_of_val_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:18.863477+00:00
-- url     : https://prove2.me/theorems/e3349b18-0f24-59ed-bb78-43c263a81c50
-- title:
--   Double Coset Divisors: zpow mem of val one
-- statement:
--   The Double Coset Divisors construction uses the zpow mem of val one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZpowMemOfValOne.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZpowMemOfValOne.lean#L11-L15

import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_a0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DoubleCosetDivisors
open Matrix
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.DoubleCosetDivisors.zpow_mem_of_val_one {O : Subring L}
    (hO : ∀ x : L, (Valued.v : L → WithZero (Multiplicative ℤ)) x ≤ 1 → x ∈ O)
    {u : L} (hu : (Valued.v : L → WithZero (Multiplicative ℤ)) u = 1) (k : ℤ) : u ^ k ∈ O := by sorry
