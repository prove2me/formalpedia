-- Prove2me | Theorems.hex_f1.hex_34.Thm_UpperTheory_V_Ws_H5_TwMap_comp
-- name    : UpperTheory.V.Ws.H5.TwMap.comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:54:37.546492+00:00
-- url     : https://prove2.me/theorems/f13427b0-9613-5074-9893-c59c5c874b46
-- title:
--   Tw Map: comp
-- statement:
--   The Tw Map construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L98-L100

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.H5
variable {l : ℕ} [Fact l.Prime]
variable {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n}

theorem UpperTheory.V.Ws.H5.TwMap.comp {B : UniversalOrdinaryDeterminantRing r} {R R' : Type} [CommRing R] [CommRing R'] {f₀ f : B.B →+* R} {γ : F.G₀ →* Rˣ}
    (h : TwMap B f₀ f γ) (e : R →+* R') : TwMap B (e.comp f₀) (e.comp f) (pushCh e γ) := by sorry
