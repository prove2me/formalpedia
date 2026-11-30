-- Prove2me | Theorems.hex_ea.hex_10.Thm_GlobalTheory_ValSelf_mul_eq_self_of_range
-- name    : GlobalTheory.ValSelf.mul_eq_self_of_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:18:09.629145+00:00
-- url     : https://prove2.me/theorems/ea103e81-c747-545a-bcfc-a0e8ebeb1514
-- title:
--   Val Self: mul eq self of range
-- statement:
--   The Val Self construction uses the mul eq self of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValEqSelf.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValEqSelf.lean#L89-L93

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_ae.hex_b5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAdm
import Definitions.hex_a5.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCMain
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Definitions.hex_75.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAdjointIntegralEndOfLadicLimit
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_73.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLadicSeparatingSequenceEmbeddingsStatement
import Definitions.hex_62.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DiagonalSplitStatement
import Definitions.hex_72.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralSeriesFrameEqProdRowsStatement
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEndomorphismPairW0Statement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlaceStatement
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValEqSelf
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ValSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {Orb : Type} {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
omit [CharZero C]

theorem GlobalTheory.ValSelf.mul_eq_self_of_range {κ α : Type} [Fintype κ] [Fintype α] {A B : Matrix κ κ C} {u : α → κ → C}
    (hB : ∀ v, ∃ b : α → C, B.mulVec v = ∑ c, b c • u c) (hA : ∀ c, A.mulVec (u c) = u c) : A * B = B := by sorry
