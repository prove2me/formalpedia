-- Prove2me | Theorems.hex_fb.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_core
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:12.746345+00:00
-- url     : https://prove2.me/theorems/fbcfac55-5e82-5ecb-8892-efb4993b94d1
-- title:
--   Local Lattice Bases: rnd core
-- statement:
--   The Local Lattice Bases construction uses the rnd core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L33-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L33-L62

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_core (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    {g G : UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ} (hg : g ∈ AdFun S emb) (hG : G ∈ AdFun S emb)
    (xc xu η η' : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (γ γ' : GL (Fin n) E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) (hγ' : γ' ∈ UJ (σ : E →+* E) J) (κ κ' k : S.U)
    (hU : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * xu.1 = xc.1 * η.1 * κ.1)
    (hD : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ' * xc.1 = xu.1 * η'.1 * κ'.1)
    (hk : k.1 = η.1 * κ.1 * η'.1 * κ'.1) (hχ : S.chi k = S.chi κ * S.chi κ')
    (hfill : G xu = g (xu * η')) :
    G (xc * η) = g xc := by sorry
