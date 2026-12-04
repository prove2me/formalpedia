-- Prove2me | Theorems.hex_dc.hex_0e.Thm_GlobalTheory_CompanionTheory_AdmIwa_RamifiedPrimeLengthBound
-- name    : GlobalTheory.CompanionTheory.AdmIwa.RamifiedPrimeLengthBound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:31.239338+00:00
-- url     : https://prove2.me/theorems/dc0e630d-16e3-5f5d-a6f0-b29354c21af7
-- title:
--   Adm Iwa: Ramified Prime Length Bound
-- statement:
--   The Adm Iwa construction uses the Ramified Prime Length Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L196-L198

import Mathlib
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticityStatement
import Definitions.hex_9f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPqStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputsStatement
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmIwa
open CompanionTheory.D.gk.admitted
variable {n : ℕ}
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable [hG : Fact (GlobalTheory.LinRed.IsLinRed G)]

theorem GlobalTheory.CompanionTheory.AdmIwa.RamifiedPrimeLengthBound {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hLR : GlobalTheory.LinRed.IsLinRed G)
    (h : PositivityTheory.Tls2.Iua.IwaOn G) : PositivityTheory.Tls2.Iua.AdmG G := by sorry
