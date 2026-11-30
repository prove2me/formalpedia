-- Prove2me | Theorems.hex_f0.hex_b5.Thm_P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd
-- name    : P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:31.965811+00:00
-- url     : https://prove2.me/theorems/f0b5a2ef-f229-5919-b632-9f4ba0a01643
-- title:
--   P2 M Formalism L2 G Cmp frames tr  6c0e431607fd: P2 M Formalism L2 G Cmp frames tr  6c0e431607fd
-- statement:
--   The P2 M Formalism L2 G Cmp frames tr  6c0e431607fd construction uses the P2 M Formalism L2 G Cmp frames tr  6c0e431607fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/FramesTr.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/FramesTr.lean#L15-L23

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}

theorem P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd (emb : Tau → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (γ : GL (Fin n) E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) (z' : Frames (gramC J emb)) : ∃ z : Frames (gramC J emb), IsTr (atInf emb γ) z' z := by sorry

alias «Formalism».«L2».«G».«Cmp».«frames_tr'» := P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd
