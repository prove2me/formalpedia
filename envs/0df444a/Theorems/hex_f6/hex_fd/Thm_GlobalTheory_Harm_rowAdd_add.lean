-- Prove2me | Theorems.hex_f6.hex_fd.Thm_GlobalTheory_Harm_rowAdd_add
-- name    : GlobalTheory.Harm.rowAdd_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:11:36.4265+00:00
-- url     : https://prove2.me/theorems/f6fd3042-c4bb-40ca-85e0-b50eb29f86cc
-- title:
--   Harm: row Add add
-- statement:
--   The Harm construction uses the row Add add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L114-L123

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.rowAdd_add (t : T) {r r' : Fin p ⊕ Fin q} (h : r ≠ r') (s s' : R) :
    (rowAdd t r r' (s + s') : Poly R T p q κ →ₐ[R] _) =
      (rowAdd t r r' s).comp (rowAdd t r r' s') := by sorry
