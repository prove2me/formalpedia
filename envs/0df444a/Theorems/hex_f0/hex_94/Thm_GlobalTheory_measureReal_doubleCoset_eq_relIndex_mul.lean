-- Prove2me | Theorems.hex_f0.hex_94.Thm_GlobalTheory_measureReal_doubleCoset_eq_relIndex_mul
-- name    : GlobalTheory.measureReal_doubleCoset_eq_relIndex_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:36.947841+00:00
-- url     : https://prove2.me/theorems/f094d89f-2452-512d-a184-b3e9e2c25267
-- title:
--   Global Theory: measure Real double Coset eq rel Index mul
-- statement:
--   The Global Theory construction uses the measure Real double Coset eq rel Index mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasureRealDoubleCosetEqRelIndexConjMul.lean#L14-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasureRealDoubleCosetEqRelIndexConjMul.lean#L14-L80

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureRealDoubleCosetEqRelIndexConjMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory

theorem GlobalTheory.measureReal_doubleCoset_eq_relIndex_mul :
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (J : Subgroup G), IsOpen (J : Set G) → IsCompact (J : Set G) → ∀ g : G,
    μ.real (DoubleCoset.doubleCoset g (J : Set G) (J : Set G)) =
      ((J.map (MulAut.conj g).toMonoidHom).relIndex J : ℝ) * μ.real (J : Set G) := by sorry
