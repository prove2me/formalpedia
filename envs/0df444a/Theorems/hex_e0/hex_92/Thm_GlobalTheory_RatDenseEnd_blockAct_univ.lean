-- Prove2me | Theorems.hex_e0.hex_92.Thm_GlobalTheory_RatDenseEnd_blockAct_univ
-- name    : GlobalTheory.RatDenseEnd.blockAct_univ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:02:16.028089+00:00
-- url     : https://prove2.me/theorems/e092061d-138a-5d69-9c6b-0372e017c898
-- title:
--   Rat Dense End: block Act univ
-- statement:
--   The Rat Dense End construction uses the block Act univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesAllOfCommutesRationalUnitaryPoints.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesAllOfCommutesRationalUnitaryPoints.lean#L15-L31

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd

theorem GlobalTheory.RatDenseEnd.blockAct_univ {K : Type} [Field K] {ι : Type} {n : ℕ} (F : MvPolynomial (ι × Fin n × Fin n) K) :
    ∃ U : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K),
      ∀ g : ι → Matrix (Fin n) (Fin n) K,
        Formalism.GradedWeylDivisibility.blockAct K g F = MvPolynomial.map (MvPolynomial.eval (fun p => g p.1 p.2.1 p.2.2)) U := by sorry
