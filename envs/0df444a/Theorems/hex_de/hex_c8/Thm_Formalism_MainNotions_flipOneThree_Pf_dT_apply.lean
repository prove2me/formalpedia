-- Prove2me | Theorems.hex_de.hex_c8.Thm_Formalism_MainNotions_flipOneThree_Pf_dT_apply
-- name    : Formalism.MainNotions.flipOneThree.Pf.dT_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:58:45.11763+00:00
-- url     : https://prove2.me/theorems/dec8110a-2c7f-5b17-a0c1-42ca2c3a961f
-- title:
--   Pf: d T apply
-- statement:
--   The Pf construction uses the d T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L52-L54

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)

theorem Formalism.MainNotions.flipOneThree.Pf.dT_apply (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (G : Module.Dual K₁ V₁) (v : V₁) : dT φK Ψ hΨ G (Ψ v) = φK (G v) := by sorry
