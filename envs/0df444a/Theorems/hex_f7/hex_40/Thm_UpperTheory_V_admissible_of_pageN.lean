-- Prove2me | Theorems.hex_f7.hex_40.Thm_UpperTheory_V_admissible_of_pageN
-- name    : UpperTheory.V.admissible_of_pageN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:30.988829+00:00
-- url     : https://prove2.me/theorems/f740592f-f5b8-5455-b411-95980b99967e
-- title:
--   V: admissible of page N
-- statement:
--   The V construction uses the admissible of page N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/AdmissibleOfPageN.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/AdmissibleOfPageN.lean#L24-L39

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7a.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_logpair
import Definitions.hex_16.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_bigpair
import Definitions.hex_8a.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_LogConductorMulHeightLeOfPageN
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_minusle
import Definitions.hex_fb.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ErrorTermsLeSqrtExpRpow
import Definitions.hex_0e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ConductorBoundsOfIsChiField
import Definitions.hex_29.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_IsCMFieldOfIsChiField
import Definitions.hex_f4.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AdmissibleOfPageN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open UpperTheory UpperTheory.V
open Formalism.HC UpperTheory.Top

theorem UpperTheory.V.admissible_of_pageN {eps Ct : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 52) (hC : 1 ≤ Ct) {e : ℝ → ℕ}
    (he : ∀ x ≥ (1 : ℝ), PageN eps x (e x)) : admitted 4 Ct e fun x => ⌊x ^ Ct⌋₊ := by sorry
