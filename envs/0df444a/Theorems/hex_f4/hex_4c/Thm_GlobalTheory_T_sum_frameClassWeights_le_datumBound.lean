-- Prove2me | Theorems.hex_f4.hex_4c.Thm_GlobalTheory_T_sum_frameClassWeights_le_datumBound
-- name    : GlobalTheory.T.sum_frameClassWeights_le_datumBound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:35:42.770373+00:00
-- url     : https://prove2.me/theorems/f44c67ef-f894-550c-8083-32d25c127cc9
-- title:
--   T: sum frame Class Weights le datum Bound
-- statement:
--   The T construction uses the sum frame Class Weights le datum Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFrameClassWeightsLeDatumBoundStatement.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFrameClassWeightsLeDatumBoundStatement.lean#L23-L24

import Mathlib
import Definitions.hex_a4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFrameClassWeightsLeDatumBound
import Mathlib
import Definitions.hex_9e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClsOmNonneg
import Definitions.hex_f7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairsWeightMulClassLeMulSum
import Definitions.hex_c5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFrameVectorMemCommonSubspace
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrEqvEquivalence
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_72.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinorsStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_c2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameClassTermCountLeCardAutStatement
import Definitions.hex_77.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometryStatement
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatibleStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormNormsMinorsEqLabelProofStatement
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFrameClassWeightsLeDatumBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc GlobalTheory.TypeAsm GlobalTheory.TypeAsm.PerRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_frameClassWeights_le_datumBound : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Std D large₂ → ∀ (W : Submodule D.host.E (VS D).V) (HW : Formalism.HermitianLatticeCounting.S6.HermSpace D.host.E W), GlobalTheory.DegAsm.IsEmb (F0 X u) HW W.subtype → ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) (j x : ℕ) (δ : ℕ → D.host.E) (d : Submodule (𝓞 D.host.E) W × Submodule (𝓞 D.host.E) (W × W)) (N : GTu Y u → GlobalTheory.DegCnt.NF (HV D) D.R.rS) (A : Finset (GTu Y u)), A.Nonempty → (∀ t ∈ A, t ∈ relSet Y u ∧ t.lam = Λ ∧ jT t = j ∧ labT t = δ ∧ AdT t (N t) ∧ (N t).IsTerm (gS D) Λ ∧ (N t).gI (gS D) Λ = x ∧ GlobalTheory.DegAsm.datOf (F0 X u) (Ft t) W.subtype (gS D) Λ = d) → ∑ b ∈ A.image (frCls Λ), clsOm Y u Λ b ≤ GlobalTheory.DegAsm.datBd D.host.E D.R.k D.R.rS (k2Del D j δ) (DbL D j δ) (NT D u) x := by sorry
