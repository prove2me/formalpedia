-- Prove2me | Theorems.hex_df.hex_8c.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq__1844f2ae31a4
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq__1844f2ae31a4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:15.126672+00:00
-- url     : https://prove2.me/theorems/df8c6197-5437-5dde-8fe7-2326a9688a4c
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases rnd fill G eq  1844f2ae31a4: P2 M Formalism L2 Global Theory Theory Local Lattice Bases rnd fill G eq  1844f2ae31a4
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases rnd fill G eq  1844f2ae31a4 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases rnd fill G eq  1844f2ae31a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L120-L126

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

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq__1844f2ae31a4 (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hs : RndStabTriv S x0) (h : Frames (gramC J emb) → ℂ)
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (a : GL (Fin n) E) (ha : a ∈ UJ (σ : E →+* E) J) (k : S.U)
    (hp : x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) a * x0.1 * k.1) (y : Frames (gramC J emb)) :
    rndFillG S emb hc x0 h x y = (S.chi k : ℂ) * h (frameTranslate emb hc a⁻¹ ((UJ (σ : E →+* E) J).inv_mem ha) y) := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«rnd_fillG_eq'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq__1844f2ae31a4
