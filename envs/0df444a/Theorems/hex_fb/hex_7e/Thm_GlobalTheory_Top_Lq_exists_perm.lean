-- Prove2me | Theorems.hex_fb.hex_7e.Thm_GlobalTheory_Top_Lq_exists_perm
-- name    : GlobalTheory.Top.Lq.exists_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:56.640123+00:00
-- url     : https://prove2.me/theorems/fb7ef068-7518-5137-8704-c773f5d7dfa9
-- title:
--   Lq: exists perm
-- statement:
--   The Lq construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean#L89-L100

import Mathlib
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumCentralIdempotentOfIrrCharacterEqSimpleStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_b5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBlocksOfCuspidalCharacterListStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLabelWeightsOfGreenCuspidalParametrisa
import Theorems.hex_b6.hex_9f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_exists_perm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_GLm_ParCoset_exists_perm
import Theorems.hex_09.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_exists_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Top GlobalTheory.Top.Lq
open CategoryTheory Polynomial GlobalTheory.GLq Formalism.IrreducibleCountingLemmas.TYPES UniqueFactorizationMonoid GlobalTheory.SerCmp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.Top.Lq.exists_perm (hG : Green) (L : LabelDatum g) {C : LabelConv (ZMod g)} (O : LabelMap (ZMod g) C) :
    ∃ σ π : (ZMod g)[X] → (ZMod g)[X], (∀ d P, IsPrimeLab d P → IsPrimeLab d (σ P) ∧ π (σ P) = P) ∧
      ∀ (d : ℕ) (V : FDRep ℂ (GL (Fin d) (ZMod g))), 1 ≤ d → Simple V → IsCuspidal (ZMod g) V →
        IsCuspOf L (σ (O.lab d V)) (fun x => V.character x) := by sorry
