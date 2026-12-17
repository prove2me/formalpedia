-- Prove2me | Theorems.hex_f7.hex_da.Thm_GlobalTheory_ZetaCoinvSplit_zeta_coinv
-- name    : GlobalTheory.ZetaCoinvSplit.zeta_coinv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:50.297615+00:00
-- url     : https://prove2.me/theorems/f7da25c3-54de-5889-9e96-9e6abdc974c3
-- title:
--   Zeta Coinv Split: zeta coinv
-- statement:
--   The Zeta Coinv Split construction uses the zeta coinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPlaceInducedIntertwinerExists.lean#L23-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPlaceInducedIntertwinerExists.lean#L23-L126

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteMapsSplitPlace
import Definitions.hex_37.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactorStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquivStatement
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExists
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.ZetaCoinvSplit
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1600000

theorem GlobalTheory.ZetaCoinvSplit.zeta_coinv : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ v, X.Good v → ∀ t : E →ₐ[F] Fv F v,
    ∃ (P : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] IndAA (Fv F v) a a' ![chrW X.α t, chrW X.β t])
      (c : GL (Fin (a + a')) (Fv F v)),
      (∀ f, ∃ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), P φ = f) ∧
      (∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), P φ = 0 → φ ∈ augAt om v) ∧
      (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v),
        ∃ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁) ∧
      ∀ h ∈ UAt σ G.W (evFin F v), ∀ g : GL (Fin (a + a')) (Fv F v),
        (mat h).map (piW t) = ((c * g * c⁻¹ : GL (Fin (a + a')) (Fv F v)) : Matrix (Fin (a + a')) (Fin (a + a')) (Fv F v)) →
        ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v),
          Acts (evFin F v) (om (1, h)) φ φ₁ → P φ₁ = indAA (Fv F v) a a' ![chrW X.α t, chrW X.β t] g (P φ) := by sorry
