-- Prove2me | Theorems.hex_f1.hex_66.Thm_GlobalTheory_LFun_exists_isInertChart
-- name    : GlobalTheory.LFun.exists_isInertChart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:06:27.31513+00:00
-- url     : https://prove2.me/theorems/f16674d1-8f54-54f6-b5e1-b8013396aa13
-- title:
--   LFun: exists is Inert Chart
-- statement:
--   The LFun construction uses the exists is Inert Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L495-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L495-L508

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open InertChart

theorem GlobalTheory.LFun.exists_isInertChart (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) (v : HeightOneSpectrum (𝓞 F)) :
    (IsUnram (E := E) v → IsSplit (E := E) v ∨ ∃ w, IsInertAt F E v w) ∧
    ∀ (w : HeightOneSpectrum (𝓞 E)) (h : w.under (𝓞 F) = v), IsInertAt F E v w →
      Function.Bijective (toCompl h) ∧ (∃! c, IsConjAt σ h c) ∧
      (∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v ↔ u = w) ∧
      Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ 2 ∧
      ∀ c, IsConjAt σ h c → (∃ ϖ, IsUnramInv ϖ c (qV F v)) ∧
        ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)), IsHermND σ J → L.FG →
          Submodule.span E (L : Set (Fin n → E)) = ⊤ → IsSelfDualAt σ J L v →
          ∃ e, IsInertChart σ J L h c e ∧ Continuous e ∧ Continuous e.symm := by sorry
