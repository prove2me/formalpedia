-- Prove2me | Theorems.hex_dd.hex_97.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_isAdicComplete_of_basis
-- name    : ReciprocityTheory.PGsh.Up.FrobeniusGroupField.isAdicComplete_of_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:07:57.156697+00:00
-- url     : https://prove2.me/theorems/dd97e552-1974-4cce-8418-dbf68474c94d
-- title:
--   Frobenius Group Field: is Adic Complete of basis
-- statement:
--   The Frobenius Group Field construction uses the is Adic Complete of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsAdicCompleteOfBasis.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsAdicCompleteOfBasis.lean#L61-L68

import Mathlib
import Definitions.hex_ab.hex_29.Def_ReciprocityTheory_DualLattices_IsAdicCompleteOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.FrobeniusGroupField
variable {p : ℕ} [hp : Fact p.Prime]

theorem ReciprocityTheory.PGsh.Up.FrobeniusGroupField.isAdicComplete_of_basis (S : Type) [CommRing S] [Algebra ℤ_[p] S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ_[p] S) : IsAdicComplete (Ideal.span {(p : S)}) S := by sorry
