-- Prove2me | Theorems.hex_ea.hex_1a.Thm_P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053
-- name    : P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:23.596523+00:00
-- url     : https://prove2.me/theorems/ea1a0edc-09c9-47ec-acd1-1e9302b9cc9b
-- title:
--   P2 M Global Theory Harm row Add Y eq bind  bbd0821ef053: P2 M Global Theory Harm row Add Y eq bind  bbd0821ef053
-- statement:
--   The P2 M Global Theory Harm row Add Y eq bind  bbd0821ef053 construction uses the P2 M Global Theory Harm row Add Y eq bind  bbd0821ef053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L47-L50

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

theorem P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053 [DecidableEq (Var T p q κ)] (t : T) (a b : Fin q) (s : R) :
    (rowAddY t a b s : Poly R T p q κ →ₐ[R] _) =
      bind₁ fun v => X v + ∑ k : κ, if v = yVar t b k then C s * X (yVar t a k) else 0 := by sorry

alias «GlobalTheory».«Harm».«rowAddY_eq_bind₁» := P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053
