-- Prove2me | Theorems.hex_e1.hex_62.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RepresentationOverSumChar_isRhoAt_of_splitsAs
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.isRhoAt_of_splitsAs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:51:09.331602+00:00
-- url     : https://prove2.me/theorems/e1627949-fd60-488a-8533-67ef73eaaaeb
-- title:
--   Representation Over Sum Char: is Rho At of splits As
-- statement:
--   The Representation Over Sum Char construction uses the is Rho At of splits As property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L117-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L117-L130

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.isRhoAt_of_splitsAs (i : N.Loc) (π : N.X i) (rπ : GE N →* GL (Fin R.nV) (N.O i))
    (ρ : GE N →* GL (Fin R.r) (N.O i)) (hr : FrobeniusMatrixCompatible N i π ((Units.coeHom _).comp rπ))
    (hs : SplitsAs N i rπ ρ) : IsRhoAt N i π ρ := by sorry
