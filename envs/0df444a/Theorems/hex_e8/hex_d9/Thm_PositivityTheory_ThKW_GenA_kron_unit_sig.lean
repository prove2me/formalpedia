-- Prove2me | Theorems.hex_e8.hex_d9.Thm_PositivityTheory_ThKW_GenA_kron_unit_sig
-- name    : PositivityTheory.ThKW.GenA.kron_unit_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:24:45.090157+00:00
-- url     : https://prove2.me/theorems/e8d94182-2682-5dd9-ac73-60692f206fce
-- title:
--   Gen A: kron unit sig
-- statement:
--   The Gen A construction uses the kron unit sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutGenA.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutGenA.lean#L41-L58

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct Matrix Kronecker Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.GenA

theorem PositivityTheory.ThKW.GenA.kron_unit_sig {K G : Type} [Field K] [FunLike G K K] [RingHomClass G K K] (σ : G) {m n : ℕ}
    {a Gm : Matrix (Fin n) (Fin n) K} {b H : Matrix (Fin m) (Fin m) K} (hG : IsUnit Gm.det)
    (ha : (a.map σ)ᵀ * Gm * a = Gm) (hb : (b.map σ)ᵀ * H * b = H) :
    ((b ⊗ₖ aᵀ).map σ)ᵀ * (H ⊗ₖ Gm⁻¹ᵀ) * (b ⊗ₖ aᵀ) = H ⊗ₖ Gm⁻¹ᵀ := by sorry
