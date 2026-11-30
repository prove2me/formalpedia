-- Prove2me | Theorems.hex_f4.hex_c3.Thm_GlobalTheory_HubLoc_vZ_le_log
-- name    : GlobalTheory.HubLoc.vZ_le_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:11.06714+00:00
-- url     : https://prove2.me/theorems/f4c3e914-b2ef-5ab8-9840-562870a00803
-- title:
--   Hub Loc: v Z le log
-- statement:
--   The Hub Loc construction uses the v Z le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L428-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L428-L431

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module NumberField IsDedekindDomain Formalism.MainNotions

theorem GlobalTheory.HubLoc.vZ_le_log (l : ℕ) [Fact l.Prime] (h : ℕ) (u : ℤ) (hu : -(h : ℤ) ≤ u ∧ u ≤ h) : LocalSituation.vZ l u ≤ Nat.log l h := by sorry
