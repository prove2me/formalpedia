-- Prove2me | Theorems.hex_f5.hex_77.Thm_GlobalTheory_LKTrip_mem_UQpts_hermStar_iff
-- name    : GlobalTheory.LKTrip.mem_UQpts_hermStar_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:10.38332+00:00
-- url     : https://prove2.me/theorems/f5778641-a088-4eff-a280-3836faf409f9
-- title:
--   LKTrip: mem UQpts herm Star iff
-- statement:
--   The LKTrip construction uses the mem UQpts herm Star iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L757-L763
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L757-L763

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}

theorem GlobalTheory.LKTrip.mem_UQpts_hermStar_iff {H : Matrix (Fin n) (Fin n) F}
    (hH : (H.map (IsCMField.complexConj F : F →+* F))ᵀ = H) (hdet : H.det ≠ 0)
    (x : (Matrix (Fin n) (Fin n) F)ˣ × ℚˣ) :
    x ∈ UQpts (hermStar H hdet) ↔ ((x.1 : Matrix (Fin n) (Fin n) F))ᵀ * H *
      (x.1 : Matrix (Fin n) (Fin n) F).map (IsCMField.complexConj F : F →+* F) = algebraMap ℚ F (x.2 : ℚ) • H := by sorry
