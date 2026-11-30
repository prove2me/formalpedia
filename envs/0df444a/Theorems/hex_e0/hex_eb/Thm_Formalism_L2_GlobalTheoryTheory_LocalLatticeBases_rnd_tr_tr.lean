-- Prove2me | Theorems.hex_e0.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_tr
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_tr_tr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:05:08.343506+00:00
-- url     : https://prove2.me/theorems/e0ebc0be-df63-4693-8d03-7d45cdeab5d8
-- title:
--   Local Lattice Bases: rnd tr tr
-- statement:
--   The Local Lattice Bases construction uses the rnd tr tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L15-L20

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_tr_tr (emb : ι → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (a b : GL (Fin n) E) (ha : a ∈ UJ (σ : E →+* E) J) (hb : b ∈ UJ (σ : E →+* E) J) (y : Frames (gramC J emb)) :
    frameTranslate emb hc a ha (frameTranslate emb hc b hb y) = frameTranslate emb hc (a * b) ((UJ (σ : E →+* E) J).mul_mem ha hb) y := by sorry
