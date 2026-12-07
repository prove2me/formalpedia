-- Prove2me | Theorems.hex_f9.hex_ac.Thm_GlobalTheory_T_local_rep_of_reading_laws
-- name    : GlobalTheory.T.local_rep_of_reading_laws
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:07.532576+00:00
-- url     : https://prove2.me/theorems/f9ac5ccb-2789-530a-9c92-dba1d89c9ae7
-- title:
--   T: local rep of reading laws
-- statement:
--   The T construction uses the local rep of reading laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalRepOfReadingLawsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalRepOfReadingLawsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalRepOfReadingLaws
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cf.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalRepOfReadingLawsStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_rep_of_reading_laws : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ S : Reading P.T, IsTrue P S → Laws S → ∀ i, RepOfLoc D.nd D.naut i := by sorry
