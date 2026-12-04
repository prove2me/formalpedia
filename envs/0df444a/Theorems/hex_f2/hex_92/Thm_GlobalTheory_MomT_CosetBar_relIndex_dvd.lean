-- Prove2me | Theorems.hex_f2.hex_92.Thm_GlobalTheory_MomT_CosetBar_relIndex_dvd
-- name    : GlobalTheory.MomT.CosetBar.relIndex_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:21.848849+00:00
-- url     : https://prove2.me/theorems/f29237a5-3ed2-58ab-b6ad-5a40c23ecaba
-- title:
--   Coset Bar: rel Index dvd
-- statement:
--   The Coset Bar construction uses the rel Index dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexNeZeroOfSmul.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexNeZeroOfSmul.lean#L61-L70

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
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
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {E H : Type} [Field E] [AddCommGroup H] [Module E H]

theorem GlobalTheory.MomT.CosetBar.relIndex_dvd (M B K : AddSubgroup H) {g p : ℕ} (hp : p.Prime) (hg : Nat.Coprime g p)
    (hK : ∀ y ∈ K, (g : E) • y ∈ B) (hfin : (B ⊓ K).relIndex M ≠ 0) :
    ∃ c : ℕ, ¬ p ∣ c ∧ B.relIndex M ∣ K.relIndex M * c := by sorry
