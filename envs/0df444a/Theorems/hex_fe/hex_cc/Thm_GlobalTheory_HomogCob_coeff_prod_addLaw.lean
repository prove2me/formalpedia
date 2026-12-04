-- Prove2me | Theorems.hex_fe.hex_cc.Thm_GlobalTheory_HomogCob_coeff_prod_addLaw
-- name    : GlobalTheory.HomogCob.coeff_prod_addLaw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:00.345695+00:00
-- url     : https://prove2.me/theorems/fecc5bae-fb1c-59aa-8ff6-78d4df83dbaf
-- title:
--   Homog Cob: coeff prod add Law
-- statement:
--   The Homog Cob construction uses the coeff prod add Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L251-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L251-L333

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.coeff_prod_addLaw (d n : ℕ) : ∀ α : Fin d →₀ ℕ, α.degree = n → ∀ β : Fin d →₀ ℕ,
    coeff (β.mapDomain Sum.inl) (α.prod fun s m => addLaw R d s ^ m) = (if α = β then 1 else 0) ∧
    ∀ i : Fin d, coeff (β.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1)
      (α.prod fun s m => addLaw R d s ^ m) = if α = β + Finsupp.single i 1 then (α i : R) else 0 := by sorry
