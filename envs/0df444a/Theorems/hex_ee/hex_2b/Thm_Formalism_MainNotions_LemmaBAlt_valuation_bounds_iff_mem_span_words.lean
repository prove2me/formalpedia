-- Prove2me | Theorems.hex_ee.hex_2b.Thm_Formalism_MainNotions_LemmaBAlt_valuation_bounds_iff_mem_span_words
-- name    : Formalism.MainNotions.LemmaBAlt.valuation_bounds_iff_mem_span_words
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:52:51.867155+00:00
-- url     : https://prove2.me/theorems/ee2ba893-07fd-5f95-aa24-537249bac3ee
-- title:
--   Lemma BAlt: valuation bounds iff mem span words
-- statement:
--   The Lemma BAlt construction uses the valuation bounds iff mem span words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L328-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L328-L336

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.valuation_bounds_iff_mem_span_words (R : Type) [CommRing R] [NeZero n] (th M : Fin N → ℤ) :
    A3at R N n LL B th M ↔ ∀ G : MvPolynomial (Fin N × Fin n) R,
      (G ∈ Pol R n B ∧ ∀ i : Fin N, ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧
        lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)) ↔
      G ∈ Submodule.span R (columnWord LL B R '' {x | ∀ i : Fin N, th i ≤ x.1.1.mu i.succ (lastIdx n) ∧
        x.1.1.mu i.succ 0 ≤ M i}) := by sorry
