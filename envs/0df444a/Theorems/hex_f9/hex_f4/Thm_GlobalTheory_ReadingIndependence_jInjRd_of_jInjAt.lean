-- Prove2me | Theorems.hex_f9.hex_f4.Thm_GlobalTheory_ReadingIndependence_jInjRd_of_jInjAt
-- name    : GlobalTheory.ReadingIndependence.jInjRd_of_jInjAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:30.9239+00:00
-- url     : https://prove2.me/theorems/f9f49ab4-9b92-540d-a600-6e5ed88bd00b
-- title:
--   Reading Independence: j Inj Rd of j Inj At
-- statement:
--   The Reading Independence construction uses the j Inj Rd of j Inj At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotJInjRdOfConst.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotJInjRdOfConst.lean#L62-L64

import Mathlib
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReadingIndependence
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Theta Formalism.BasicNotions.TH

theorem GlobalTheory.ReadingIndependence.jInjRd_of_jInjAt {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hd : Dom a n) (hJ : JInjAt h j hj a n hd) : JInjRd T j a n := by sorry
