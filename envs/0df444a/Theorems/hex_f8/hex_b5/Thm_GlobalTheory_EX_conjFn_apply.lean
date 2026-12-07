-- Prove2me | Theorems.hex_f8.hex_b5.Thm_GlobalTheory_EX_conjFn_apply
-- name    : GlobalTheory.EX.conjFn_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:23.231476+00:00
-- url     : https://prove2.me/theorems/f8b5fcff-f0e8-566d-9618-a09dd43e435b
-- title:
--   EX: conj Fn apply
-- statement:
--   The EX construction uses the conj Fn apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JoinEquivEqAtReference.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JoinEquivEqAtReference.lean#L34-L50

import Mathlib
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_cd.hex_77.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JoinEquivEqAtReference
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Forms Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.RecTie
open NumberField IsDedekindDomain Matrix GlobalTheory.BigTop GlobalTheory.Mem.R3 GlobalTheory.Core.Rk.Top
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.EX.conjFn_apply {G : ι → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ τ, (G τ).IsHermitian) (s : ι → ℤ) (P : Pol ℂ ι n) (y : Frames G) :
    conjFn G s P y = starRingEnd ℂ ((∏ τ, ((G τ)ᵀ * (y.1 τ).map (starRingEnd ℂ)).det ^ s τ) *
      MvPolynomial.eval (fun x : ι × Fin n × Fin n => ((G x.1)ᵀ * (y.1 x.1).map (starRingEnd ℂ)) x.2.1 x.2.2) P) := by sorry
