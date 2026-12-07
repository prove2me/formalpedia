-- Prove2me | Theorems.hex_ed.hex_64.Thm_GlobalTheory_ClassSumRule_exists_isometry_of_adjoint
-- name    : GlobalTheory.ClassSumRule.exists_isometry_of_adjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:29.015488+00:00
-- url     : https://prove2.me/theorems/ed6459ef-3972-5e54-931e-3f3b69dafb4c
-- title:
--   Class Sum Rule: exists isometry of adjoint
-- statement:
--   The Class Sum Rule construction uses the exists isometry of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesSixth.lean#L197-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesSixth.lean#L197-L231

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassSumRule
open GlobalTheory.LevelActionPinned GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter
variable {D : D7}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.ClassSumRule.exists_isometry_of_adjoint {l l₂ : Level H} (hM : l.M ∣ l₂.M) (hb : l₂.Mb ≤ l.Mb)
    (σq : LevQ Dw l₂ ≃ₗ[𝓞 E] LevQ Dw l₂) (σc : LevQc Dw l₂ ≃ₗ[𝓞 E] LevQc Dw l₂)
    (h1 : ∀ a b : Dw.La, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk b →
      a - b ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La))
    (h2 : ∀ (x : LevQc Dw l₂) (q : LevQ Dw l₂),
      (l₂.M : ℤ) ∣ Dw.EF (qRep (σc x)) (cSep l₂ • levRep (σq q)) - Dw.EF (qRep x) (cSep l₂ • levRep q)) :
    ∃ s : Sim Dw, (∀ n, s.ν n = 1) ∧ (∀ a, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk (s.f l₂.M a)) ∧
      (∀ a, σc (Submodule.Quotient.mk a) = Submodule.Quotient.mk (s.f l₂.M a)) ∧
      ∀ a, s.f l₂.M a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La) := by sorry
