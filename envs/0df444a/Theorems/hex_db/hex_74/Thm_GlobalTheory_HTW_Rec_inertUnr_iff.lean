-- Prove2me | Theorems.hex_db.hex_74.Thm_GlobalTheory_HTW_Rec_inertUnr_iff
-- name    : GlobalTheory.HTW.Rec.inertUnr_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:04:38.018823+00:00
-- url     : https://prove2.me/theorems/db74c1db-36fb-45bb-9572-12ccd1dd0993
-- title:
--   Rec: inert Unr iff
-- statement:
--   The Rec construction uses the inert Unr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotDvdCondN.lean#L197-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotDvdCondN.lean#L197-L208

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N

theorem GlobalTheory.HTW.Rec.inertUnr_iff (D : D7) (p : ℕ) : InertUnr D p ↔
    Ne p 2 ∧ p ≠ D.host.q ∧ p ≠ D.host.d ∧ jacobiSym (-(D.host.d : ℤ)) p ≠ 1 := by sorry
