-- Prove2me | Theorems.hex_ee.hex_39.Thm_GlobalTheory_SplitParLeft_parD_fix_left
-- name    : GlobalTheory.SplitParLeft.parD_fix_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:28.077704+00:00
-- url     : https://prove2.me/theorems/ee39c008-42eb-5104-b0db-2cff33947736
-- title:
--   Split Par Left: par D fix left
-- statement:
--   The Split Par Left construction uses the par D fix left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorDualPair.lean#L261-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorDualPair.lean#L261-L306

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_b7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilInertPlaceVacuumEigenfunction
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_ca.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantDoubledFormConjProduct
import Definitions.hex_53.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSiegelParabolicDiagonalActionIntegral
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaIntegralAtInertPlace
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_88.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorDualPair
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SplitParLeft
open GlobalTheory.DblVacLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitParLeft.parD_fix_left : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F), Formalism.MainNotions.SchurIrreducible.IsSplit (E := E) v → v ∉ X.T → PsiUnr B.ψ v → (2 : 𝓞 F) ∉ v.asIdeal →
    G.M'.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1 →
    ∀ (d' : Darboux (symp (cA σ) (-1) (incM F G.W.J) (incM F G.V'.J)) (Fin a' × Fin (a + a'))),
      (∀ x : Matrix (Fin a') (Fin (a + a')) (AE F E), d'.e xᵀ = G.M'.co.e x) →
    ∀ (dd : Darboux (symp (cA σ) (-1) (incM F G.W.J) (dbl (incM F G.V'.J))) (Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a')))
      (omd : UG (cA σ) (dbl (incM F G.V'.J)) →* Module.End ℂ ((Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a') → AF F) → ℂ)),
      IsDblCoord (cA σ) (-1) (incM F G.W.J) (incM F G.V'.J) d' dd →
      IsUWeilSplit (cA σ) (adeleClass F) B.ψ (-1) (incM F G.W.J) (dbl (incM F G.V'.J)) dd (X.α / X.β) (diagCols (Fin a')) omd →
    ∀ R : (Fin a' × Fin (a + a') → AF F) → ℂ, R 0 ≠ 0 → Rest (evFin F v) (G.M'.vac v) R →
    ∀ p ∈ GlobalTheory.InertDbl.ParD σ G.V' v, omd p (GlobalTheory.InertDbl.dblFun (tens (evFin F v) (G.M'.vac v) R)) =
      GlobalTheory.InertDbl.dblFun (tens (evFin F v) (G.M'.vac v) R) := by sorry
