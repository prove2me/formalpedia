-- Prove2me | Theorems.hex_db.hex_b0.Thm_GlobalTheory_ThetaAllFibres_mem_nonzeroLocus_of_h0Sec
-- name    : GlobalTheory.ThetaAllFibres.mem_nonzeroLocus_of_h0Sec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:30.708098+00:00
-- url     : https://prove2.me/theorems/dbb053ad-de3b-53ec-a603-14b7a8fdda70
-- title:
--   Theta All Fibres: mem nonzero Locus of h0 Sec
-- statement:
--   The Theta All Fibres construction uses the mem nonzero Locus of h0 Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionOfArcNonzeroOnFibres.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionOfArcNonzeroOnFibres.lean#L21-L27

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionOfArcNonzeroOnFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ThetaAllFibres

theorem GlobalTheory.ThetaAllFibres.mem_nonzeroLocus_of_h0Sec {X : Scheme.{0}} {L : LB X} {σ : Out.H0 L 1} {θ : LB.Sec L} (h : SectionOfLineBundleOne σ θ) {x : X}
    (hx : x ∈ Out.nonzeroLocus σ) : x ∈ Out.nonzeroLocus θ := by sorry
