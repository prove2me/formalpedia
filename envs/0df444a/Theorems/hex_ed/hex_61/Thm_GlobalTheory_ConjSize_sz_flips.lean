-- Prove2me | Theorems.hex_ed.hex_61.Thm_GlobalTheory_ConjSize_sz_flips
-- name    : GlobalTheory.ConjSize.sz_flips
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:12.225647+00:00
-- url     : https://prove2.me/theorems/ed61977b-3f1d-5a06-87c4-dc784e04a33c
-- title:
--   Conj Size: sz flips
-- statement:
--   The Conj Size construction uses the sz flips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L407-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L407-L445

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OppositePathLocalTotalTensorMemCoefficientField
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRamifiedCharDetSingularMatrixCosetEqZero
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_37.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrameFin
import Definitions.hex_03.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolKOLeResCardPowOfCongruenceLe
import Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
import Definitions.hex_c6.hex_8c.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchFlip
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f8.hex_33.Thm_GlobalTheory_ConjSize_Sz_one
import Theorems.hex_ba.hex_c4.Thm_GlobalTheory_ConjSize_Un_one
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory GlobalTheory.ConjSize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {K : Type} [Field K] {ι τ : K →+* ℂ}
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.ConjSize.sz_flips {G : Grid k} {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ)
    (hψc : HasConductor ψ 1) (he : 1 ≤ e) (habs : ∀ u : kˣ, apow u (1 / 2) ∈ Set.range ι)
    (hψ : ∀ x : k, valuation k (((ϖ ^ e : kˣ) : k) * x) ≤ 1 → Un ι τ (ψ x : ℂ)) (M : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (S : G.PiLocalization₂) (B : ℝ),
      (∀ x ∈ l, G.rank (x.1 + 1, x.2 + 1) ≤ M ∧ CondLE ϖ e (G.nu x.1 x.2) ∧ ¬ IsUnram (G.nu x.1 x.2) ∧
        ∀ u, Un ι τ (G.nu x.1 x.2 u : ℂ)) →
      CanFlip S.path l → (∀ X, IsOpen (S.level X : Set (GL (Fin (G.rank X)) k)) ∧ S.level X ≤ KO k _ ∧
        glLatCong (ϖ ^ e) (SplitFlip.stdLat k _) ≤ S.level X) →
      G.IsTensor ϖ e S.path S.tensor → (∀ z, Sz ι τ (S.tensor z) B) →
      ∀ z, Sz ι τ ((S.flips .one ψ ϖ e l).tensor z) ((resCard k : ℝ) ^ (6 * e * M ^ 2 * l.length) * B) := by sorry
