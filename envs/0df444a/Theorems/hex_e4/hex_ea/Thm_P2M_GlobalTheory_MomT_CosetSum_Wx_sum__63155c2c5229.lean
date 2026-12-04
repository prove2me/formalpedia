-- Prove2me | Theorems.hex_e4.hex_ea.Thm_P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
-- name    : P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:23.456891+00:00
-- url     : https://prove2.me/theorems/e4ea52bd-932d-52a6-ba9c-66e9711e7a9c
-- title:
--   P2 M Global Theory Mom T Coset Sum Wx sum  63155c2c5229: P2 M Global Theory Mom T Coset Sum Wx sum  63155c2c5229
-- statement:
--   The P2 M Global Theory Mom T Coset Sum Wx sum  63155c2c5229 construction uses the P2 M Global Theory Mom T Coset Sum Wx sum  63155c2c5229 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L285-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L285-L287

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229 {κ : Type} (x : HomE X.E a b) (T : Finset κ) (F : κ → VCx X.Tau a b → ℂ) (z : VCx X.Tau a b) :
    Wx A x (fun z => ∑ i ∈ T, F i z) z = ∑ i ∈ T, Wx A x (F i) z := by sorry

alias «GlobalTheory».«MomT».«CosetSum».«Wx_sum'» := P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
