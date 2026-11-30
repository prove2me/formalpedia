-- Prove2me | Theorems.hex_fa.hex_e6.Thm_P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0
-- name    : P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:49:57.029196+00:00
-- url     : https://prove2.me/theorems/fae6eeb1-402d-415a-80a2-77ae38078c65
-- title:
--   P2 M Chow Form Height Comparison  CF A cone of homog 73fe1d7e28b0: P2 M Chow Form Height Comparison  CF A cone of homog 73fe1d7e28b0
-- statement:
--   The P2 M Chow Form Height Comparison  CF A cone of homog 73fe1d7e28b0 construction uses the P2 M Chow Form Height Comparison  CF A cone of homog 73fe1d7e28b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L17-L25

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

theorem P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0 {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    cone c t g = Polynomial.X ^ d * Polynomial.C (eval₂Hom c t g) := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«cone_of_homog» := P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0
