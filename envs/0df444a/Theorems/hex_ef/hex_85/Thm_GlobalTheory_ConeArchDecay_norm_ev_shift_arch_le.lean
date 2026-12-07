-- Prove2me | Theorems.hex_ef.hex_85.Thm_GlobalTheory_ConeArchDecay_norm_ev_shift_arch_le
-- name    : GlobalTheory.ConeArchDecay.norm_ev_shift_arch_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:39:19.841371+00:00
-- url     : https://prove2.me/theorems/ef854df4-667a-53c7-bb32-477ec7c88789
-- title:
--   Cone Arch Decay: norm ev shift arch le
-- statement:
--   The Cone Arch Decay construction uses the norm ev shift arch le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleThird.lean#L132-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleThird.lean#L132-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThird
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeArchDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ConeArchDecay.norm_ev_shift_arch_le : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F), ∀ S : Set (SInf F (Fin (b + 2) × Fin (b + 2 + a'))), IsCompact S → ∀ N : ℕ, ∃ C : ℝ,
      ∀ f ∈ S, ∀ t : AE F E, (pairA F 1 0 : AF F) • t = t → ∀ y : Fin b × Fin (b + a') → AF F,
        ‖e (G.M.co.rho B.ψ (t • Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (pureA F f g)) y‖ ≤
          C * ((1 + GlobalTheory.IdeleDecay.size F E t) ^ N)⁻¹ := by sorry
