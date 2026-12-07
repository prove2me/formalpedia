-- Prove2me | Theorems.hex_e0.hex_d8.Thm_GlobalTheory_LevTransl_term_eq
-- name    : GlobalTheory.LevTransl.term_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:26.374705+00:00
-- url     : https://prove2.me/theorems/e0d88479-97dd-5232-b820-6115386bd4e5
-- title:
--   Lev Transl: term eq
-- statement:
--   The Lev Transl construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConstTwistedSumFockVectorsPrincipalDatum.lean#L158-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConstTwistedSumFockVectorsPrincipalDatum.lean#L158-L195

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LevTransl
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.DualType Matrix
open Classical

theorem GlobalTheory.LevTransl.term_eq (B : Base S T) {ψ : Twist D Circle} (hQ : B.admitted ψ.Q) {g : GA D S}
    (hk : Lev.finE S g ∈ lev D.sp.cm S.gram B.F.βS (B.levS ψ)) (y : Reds D S.rank T.rank) (y' : Reds D T.rank S.rank) :
    ((levFn B.F.βS (B.levS ψ) (Lev.finE S g) * vacC B ψ g 1 : ℂˣ) : ℂ) *
      (omegaK B.G.Pg (fun PP => (redFn B.F.βS PP (Lev.finE S g⁻¹)).val * y PP * ((redFn B.F.βT PP (Lev.finE T 1))⁻¹).val) *
        B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1))
          (fun PP => (redFn B.F.βT PP (Lev.finE T 1)).val * y' PP * ((redFn B.F.βS PP (Lev.finE S g⁻¹))⁻¹).val)) =
    (if (∀ PP ∈ B.G.Pg, LowZero T.rank (y PP)) ∧
        ∀ PP : ↥B.G.Pg, (upperLeftBlock B.hr (redFn B.F.βS PP.1 (Lev.finE S g))).val = topL T.rank (y PP.1) then
      ((B.G.P.chi ⟨_, hk.2⟩ : ℂˣ) : ℂ) *
        ∏ PP : ↥B.G.Pg, ((B.G.muC PP.1 (GeneralLinearGroup.det (rTup B.F.βS (B.levS ψ) (Lev.finE S g) PP)) : ℂˣ) : ℂ)⁻¹
      else 0) * B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1)) y' := by sorry
