-- Prove2me | Theorems.hex_dc.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_addR
-- name    : Formalism.L2.FormalSeriesBounds.VS.HK_addR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:59:11.273664+00:00
-- url     : https://prove2.me/theorems/dcf66839-9f92-5104-9d6c-cc6b9bcff777
-- title:
--   VS: HK add R
-- statement:
--   The VS construction uses the HK add R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L54-L58

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))

theorem Formalism.L2.FormalSeriesBounds.VS.HK_addR {κ κ₁ κ₂ : WVO (IS I0) → C} (h : GK Y p κ) (h₁ : GK Y p κ₁) (h₂ : GK Y p κ₂) :
    Cg V (AA Y p) (HK Y p κ (κ₁ + κ₂)) (HK Y p κ κ₁ + HK Y p κ κ₂) := by sorry
