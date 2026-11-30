-- Prove2me | Theorems.hex_ea.hex_88.Thm_GlobalTheory_PsiBasis_existsUnique_decomp
-- name    : GlobalTheory.PsiBasis.existsUnique_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:47.823794+00:00
-- url     : https://prove2.me/theorems/ea88086a-2cfb-430a-981f-72feccb27ffd
-- title:
--   Psi Basis: exists Unique decomp
-- statement:
--   The Psi Basis construction uses the exists Unique decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompOneAddPowMul.lean#L109-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompOneAddPowMul.lean#L109-L135

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
variable (l : ℕ) (hl : 0 < l) (φ : k⸨X⸩ →+* k⸨X⸩)
  (hφ : ∀ (x : k⸨X⸩) (m : ℤ), (φ x).coeff m = if (l : ℤ) ∣ m then x.coeff (m / l) else 0)
include hl hφ

theorem GlobalTheory.PsiBasis.existsUnique_decomp (y : k⸨X⸩) :
    ∃! x : Fin l → k⸨X⸩, y = ∑ j : Fin l,
      (1 + (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩)) ^ j.val * φ (x j) := by sorry
