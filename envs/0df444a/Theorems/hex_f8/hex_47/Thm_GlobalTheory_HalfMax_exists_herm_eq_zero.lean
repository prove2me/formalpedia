-- Prove2me | Theorems.hex_f8.hex_47.Thm_GlobalTheory_HalfMax_exists_herm_eq_zero
-- name    : GlobalTheory.HalfMax.exists_herm_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:53.92671+00:00
-- url     : https://prove2.me/theorems/f8473d2e-2cc7-51af-9433-8e6ee6a040f9
-- title:
--   Half Max: exists herm eq zero
-- statement:
--   The Half Max construction uses the exists herm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L21-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L21-L56

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
open GlobalTheory.HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HalfMax.exists_herm_eq_zero (X : Data E r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ X.dom, ∀ v ∈ X.Λ,
      (∀ τ : X.Ψ, X.c τ * X.maj z τ (Data.emb τ.1 v) < δ) → herm X.Gm v v = 0 := by sorry
