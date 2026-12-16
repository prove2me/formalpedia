-- Prove2me | Theorems.hex_e8.hex_bd.Thm_GlobalTheory_ThK_CtInt_integrableOn_of_invariant
-- name    : GlobalTheory.ThK.CtInt.integrableOn_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:46.824544+00:00
-- url     : https://prove2.me/theorems/e8bd8e38-4acd-5b2d-bde3-f2ec0a37362f
-- title:
--   Ct Int: integrable On of invariant
-- statement:
--   The Ct Int construction uses the integrable On of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarFundamentalDomainExists.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarFundamentalDomainExists.lean#L19-L30

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_9b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuousStatement
import Definitions.hex_94.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSetStatement
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CtInt
attribute [local instance] GlobalTheory.ThK.CtInt.topRingAE'

theorem GlobalTheory.ThK.CtInt.integrableOn_of_invariant {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {S : Subgroup (UA σ J)} {Γ : Subgroup S}
    {f : S → ℂ} (hf : Continuous f) (hinv : ∀ γ ∈ Γ, ∀ u, f (γ * u) = f u)
    {K : Set S} (hK : IsCompact K) (hcov : ∀ u : S, ∃ γ ∈ Γ, γ * u ∈ K)
    (μ : Measure S) {s : Set S} (hs : μ s ≠ ⊤) : IntegrableOn f s μ := by sorry
