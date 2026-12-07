-- Prove2me | Theorems.hex_fa.hex_9d.Thm_GlobalTheory_SplitVacV_siegel_eigen_eq_one_any
-- name    : GlobalTheory.SplitVacV.siegel_eigen_eq_one_any
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:26:48.741088+00:00
-- url     : https://prove2.me/theorems/fa9d6912-1961-5849-8a31-3fa5a9ca3aef
-- title:
--   Split Vac V: siegel eigen eq one any
-- statement:
--   The Split Vac V construction uses the siegel eigen eq one any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorSource.lean#L22-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorSource.lean#L22-L82

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalStabilizerDoubledVacuumEigenvalueEqOne
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlace
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzTensorNeZeroStatement
import Definitions.hex_ef.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMemStatement
import Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizerStatement
import Definitions.hex_8c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMemStatement
import Definitions.hex_68.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorBaseStatement
import Definitions.hex_da.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceDiagonalStabilizerGeneratedHermitianDoStatement
import Definitions.hex_69.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorSource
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
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitVacV
open GlobalTheory.DblVacSiegel

theorem GlobalTheory.SplitVacV.siegel_eigen_eq_one_any : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F), v ∉ X.T →
    ∀ (d' : Darboux (symp (cA σ) (-1 : AE F E) (incM F G.W.J) (incM F G.V.J)) (Fin a × Fin (a + a'))),
    ∀ (dd : Darboux (symp (cA σ) (-1 : AE F E) (incM F G.W.J) (dbl (incM F G.V.J))) ((Fin a × Fin (a + a')) ⊕ (Fin a × Fin (a + a'))))
      (omd : GlobalTheory.DblVac.UD σ G.V →* Module.End ℂ (((Fin a × Fin (a + a')) ⊕ (Fin a × Fin (a + a')) → AF F) → ℂ)),
    IsDblCoord (cA σ) (-1 : AE F E) (incM F G.W.J) (incM F G.V.J) d' dd →
    IsUWeilSplit (cA σ) (adeleClass F) B.ψ (-1 : AE F E) (incM F G.W.J) (dbl (incM F G.V.J)) dd (X.β / X.α) (diagCols (Fin a)) omd →
    ∀ r : (Fin a × Fin (a + a') → AF F) → ℂ, Rest (evFin F v) (G.M.vac v) r → tens (evFin F v) (G.M.vac v) r ≠ 0 →
    ∀ p ∈ GlobalTheory.DblVac.KD σ G.V v, p ∈ GlobalTheory.DblVac.PDiag σ G.V → ∀ μ : ℂ,
      omd p (boxFun (tens (evFin F v) (G.M.vac v) r) (fun x => star (tens (evFin F v) (G.M.vac v) r x))) =
        μ • boxFun (tens (evFin F v) (G.M.vac v) r) (fun x => star (tens (evFin F v) (G.M.vac v) r x)) → μ = 1 := by sorry
