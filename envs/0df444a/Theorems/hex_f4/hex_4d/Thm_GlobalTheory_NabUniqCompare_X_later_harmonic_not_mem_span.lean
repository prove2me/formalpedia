-- Prove2me | Theorems.hex_f4.hex_4d.Thm_GlobalTheory_NabUniqCompare_X_later_harmonic_not_mem_span
-- name    : GlobalTheory.NabUniqCompare.X_later_harmonic_not_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:26:07.956335+00:00
-- url     : https://prove2.me/theorems/f44d1ee5-74f0-4cc5-a6b9-b6bc6634a32c
-- title:
--   Nab Uniq Compare: X later harmonic not mem span
-- statement:
--   The Nab Uniq Compare construction uses the X later harmonic not mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L158-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L158-L173

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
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
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)

theorem GlobalTheory.NabUniqCompare.X_later_harmonic_not_mem_span {n : ℕ} (τ : E →+* ℂ) (i i' : Fin (Dw.mult τ)) (h : i' < i) (b : Fin n) :
    IsHarmonic c (MvPolynomial.X ⟨τ, i, b⟩ : MvPolynomial (LtN Dw n) c.F) ∧
      (MvPolynomial.X ⟨τ, i, b⟩ : MvPolynomial (LtN Dw n) c.F) ∉
        Submodule.span c.F {P' : MvPolynomial (LtN Dw n) c.F | IsTopHarmonic c P'} := by sorry
