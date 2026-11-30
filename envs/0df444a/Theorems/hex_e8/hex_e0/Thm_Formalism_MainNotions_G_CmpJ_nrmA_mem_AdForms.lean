-- Prove2me | Theorems.hex_e8.hex_e0.Thm_Formalism_MainNotions_G_CmpJ_nrmA_mem_AdForms
-- name    : Formalism.MainNotions.G.CmpJ.nrmA_mem_AdForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:28:08.171115+00:00
-- url     : https://prove2.me/theorems/e8e0483c-434c-5dd4-949f-9bf632106bb2
-- title:
--   Cmp J: nrm A mem Ad Forms
-- statement:
--   The Cmp J construction uses the nrm A mem Ad Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L162-L168

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}

theorem Formalism.MainNotions.G.CmpJ.nrmA_mem_AdForms (hn : 0 < n) (X : DetTw S emb c) (lam : Tau → DomWeight n)
    (g : UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ) :
    nrmA X g ∈ AdForms S emb lam ↔ g ∈ AdForms S emb (fun τ => shW (lam τ) c) := by sorry
