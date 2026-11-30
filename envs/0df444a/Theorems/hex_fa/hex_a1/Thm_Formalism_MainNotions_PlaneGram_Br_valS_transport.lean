-- Prove2me | Theorems.hex_fa.hex_a1.Thm_Formalism_MainNotions_PlaneGram_Br_valS_transport
-- name    : Formalism.MainNotions.PlaneGram.Br.valS_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:56.797255+00:00
-- url     : https://prove2.me/theorems/faa16da6-7788-57ec-95ef-31cf8498529c
-- title:
--   Br: val S transport
-- statement:
--   The Br construction uses the val S transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L66-L76

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {K : Type} [Field K] {L L' : Type} {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.Br.valS_transport [DecidableEq L'] [NeZero r] (g : L → L') (hg : Function.Injective g) (sg' : L' → Bool)
    (S' : Finset L') (LL : G.Letters L) (S : Set L) (h1 : ∀ i, LL.vec i = sg' (g i)) (h2 : ∀ i, i ∈ S ↔ g i ∈ S')
    (F : MvPolynomial (L × Fin r) K) :
    valS sg' S' (rename (Prod.map g id) F) = G.valS LL S F := by sorry
