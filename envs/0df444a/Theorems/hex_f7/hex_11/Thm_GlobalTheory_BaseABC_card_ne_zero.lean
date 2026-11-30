-- Prove2me | Theorems.hex_f7.hex_11.Thm_GlobalTheory_BaseABC_card_ne_zero
-- name    : GlobalTheory.BaseABC.card_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:37.440983+00:00
-- url     : https://prove2.me/theorems/f711e19e-f1fb-5bb6-a9d1-ed1495ee98ac
-- title:
--   Base ABC: card ne zero
-- statement:
--   The Base ABC construction uses the card ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L18-L33

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
import Theorems.hex_b1.hex_d3.Thm_GlobalTheory_Present_RedLat_card_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]

theorem GlobalTheory.BaseABC.card_ne_zero (l : ℕ) [Fact l.Prime] [CharP k l] {α : Type} (s : Finset α)
    (e : {δ // δ ∈ s} ≃ {z : ℤ_[l] // z ^ (l - 1) = 1}) : ((s.card : ℕ) : k) ≠ 0 := by sorry
