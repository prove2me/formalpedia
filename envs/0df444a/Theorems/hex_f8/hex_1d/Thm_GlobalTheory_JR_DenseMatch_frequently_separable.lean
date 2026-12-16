-- Prove2me | Theorems.hex_f8.hex_1d.Thm_GlobalTheory_JR_DenseMatch_frequently_separable
-- name    : GlobalTheory.JR.DenseMatch.frequently_separable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:02.372275+00:00
-- url     : https://prove2.me/theorems/f81dea84-057f-5a92-8c30-86e9af1edfcb
-- title:
--   Dense Match: frequently separable
-- statement:
--   The Dense Match construction uses the frequently separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L123-L137

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_42.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyConStatement
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.DenseMatch

theorem GlobalTheory.JR.DenseMatch.frequently_separable {F : Type} [NontriviallyNormedField F] [CharZero F] :
    ∀ (r : ℕ) (a₀ : Inv r F), ∃ᶠ a in 𝓝 a₀, (companion a.1).charpoly.Separable
  := by sorry
