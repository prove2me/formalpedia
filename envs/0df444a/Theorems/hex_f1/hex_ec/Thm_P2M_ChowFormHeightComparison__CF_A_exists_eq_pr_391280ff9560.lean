-- Prove2me | Theorems.hex_f1.hex_ec.Thm_P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
-- name    : P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:47.201135+00:00
-- url     : https://prove2.me/theorems/f1ec6bc5-8253-4b8d-b825-0558d187c1e1
-- title:
--   P2 M Chow Form Height Comparison  CF A exists eq pr 391280ff9560: P2 M Chow Form Height Comparison  CF A exists eq pr 391280ff9560
-- statement:
--   The P2 M Chow Form Height Comparison  CF A exists eq pr 391280ff9560 construction uses the P2 M Chow Form Height Comparison  CF A exists eq pr 391280ff9560 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L106-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L106-L133

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560 (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) {W : Ideal (MvPolynomial (Fin m) R)}
    (hp : W.IsPrime) (hh : IsHomogIdeal W) (hX : X k ∉ W) (hle : pr c t ⊥ ≤ W) :
    ∃ q : Ideal A, q.IsPrime ∧ pr c t q = W := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«exists_eq_pr» := P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
