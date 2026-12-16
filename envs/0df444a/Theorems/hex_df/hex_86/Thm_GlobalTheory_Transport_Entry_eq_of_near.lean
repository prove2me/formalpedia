-- Prove2me | Theorems.hex_df.hex_86.Thm_GlobalTheory_Transport_Entry_eq_of_near
-- name    : GlobalTheory.Transport.Entry.eq_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:19.649489+00:00
-- url     : https://prove2.me/theorems/df8695c2-b800-5471-a81e-f55e647f9f60
-- title:
--   Entry: eq of near
-- statement:
--   The Entry construction uses the eq of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvOfNear.lean#L140-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvOfNear.lean#L140-L207

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_d8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCharDetEqOneOfCongrOneModPow
import Definitions.hex_27.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvOfNear
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Entry
open NumberField IsDedekindDomain Matrix
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {a b : ℕ}

theorem GlobalTheory.Transport.Entry.eq_of_near {K : Type} (Ξ : HomE E a b → K) {c d : E} (hc0 : c ≠ 0) (hc : P.valuation E c < 1) (hd0 : d ≠ 0)
    (hcong : ∀ (k : Sp E a ≃ₗ[E] Sp E a) (k' : Sp E b ≃ₗ[E] Sp E b),
      (∀ s l, IntAt P (c⁻¹ * (k (Pi.single s (1 : E)) l - (Pi.single s (1 : E) : Sp E a) l))) →
      (∀ s l, IntAt P (c⁻¹ * (k' (Pi.single s (1 : E)) l - (Pi.single s (1 : E) : Sp E b) l))) → ∀ x, Ξ (inFr k k' x) = Ξ x)
    (hinv : ∀ x z : HomE E a b, (∀ s l, IntAt P (d⁻¹ * z (Pi.single s 1) l)) → Ξ (x + z) = Ξ x)
    (x x' : HomE E a b) (U : Matrix (Fin a) (Fin a) (P.adicCompletion E)) (U' : Matrix (Fin b) (Fin b) (P.adicCompletion E))
    (hU : MLe Valued.v (U - 1) (P.valuation E c)) (hU' : MLe Valued.v (U' - 1) (P.valuation E c))
    (h : MLe Valued.v (U' * (LinearMap.toMatrix' x').map (algebraMap E (P.adicCompletion E)) -
      (LinearMap.toMatrix' x).map (algebraMap E (P.adicCompletion E)) * U) (P.valuation E d)) : Ξ x' = Ξ x := by sorry
