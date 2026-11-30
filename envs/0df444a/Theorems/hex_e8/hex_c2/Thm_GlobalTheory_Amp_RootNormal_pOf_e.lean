-- Prove2me | Theorems.hex_e8.hex_c2.Thm_GlobalTheory_Amp_RootNormal_pOf_e
-- name    : GlobalTheory.Amp.RootNormal.pOf_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:11:54.3818+00:00
-- url     : https://prove2.me/theorems/e8c257e4-95b6-5e98-9400-52cf2b9947f5
-- title:
--   Root Normal: p Of e
-- statement:
--   The Root Normal construction uses the p Of e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureEqNormalFormRootMeasure.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureEqNormalFormRootMeasure.lean#L98-L99

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_6f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerNormalFormBlockUnitriangularStatement
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlagsStatement
import Definitions.hex_0d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureEqNormalFormRootMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RootNormal
variable {k r : ℕ}

theorem GlobalTheory.Amp.RootNormal.pOf_e (q : PPar k r) (a : Fin r) : pOf k r q *ᵥ bvec (eI k r a) = bvec (eI k r a) := by sorry
