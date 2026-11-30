-- Prove2me | Theorems.hex_e0.hex_99.Thm_Formalism_ZetaNonvanishing_EisensteinGaussValuationBounds_cvr_gaussV_letter
-- name    : Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_gaussV_letter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:46:49.469173+00:00
-- url     : https://prove2.me/theorems/e0993c7a-b35e-4df0-a6ab-5ae106aefde9
-- title:
--   Eisenstein Gauss Valuation Bounds: cvr gauss V letter
-- statement:
--   The Eisenstein Gauss Valuation Bounds construction uses the cvr gauss V letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/LemmaCRam.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/LemmaCRam.lean#L13-L19

import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_74.hex_3f.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_GaussRam
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f8.hex_df.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LemmaCRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_gaussV_letter {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (he : 1 ≤ e) {x : ℝ} (hx : 0 < x)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (E : Polynomial O) (u : PowerSeries O) (s : ℕ)
    (hEis : EisE ϖ e E (ℓ ^ s)) (hu : IsUnit u) :
    gaussV x (u * (E : PowerSeries O)) = ENNReal.ofReal (min (e : ℝ) (x * (ℓ : ℝ) ^ s)) := by sorry
