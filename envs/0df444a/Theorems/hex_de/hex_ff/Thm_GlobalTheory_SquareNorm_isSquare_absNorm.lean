-- Prove2me | Theorems.hex_de.hex_ff.Thm_GlobalTheory_SquareNorm_isSquare_absNorm
-- name    : GlobalTheory.SquareNorm.isSquare_absNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:58.483826+00:00
-- url     : https://prove2.me/theorems/deffded7-84ca-5d4c-9b2b-2c2636f280fc
-- title:
--   Square Norm: is Square abs Norm
-- statement:
--   The Square Norm construction uses the is Square abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdeal.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdeal.lean#L53-L61

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.SquareNorm
open NumberField IsDedekindDomain Formalism.L2.Pj

theorem GlobalTheory.SquareNorm.isSquare_absNorm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (𝔡 : Ideal (𝓞 E)), 𝔡 ≠ ⊥ → 𝔡.map (H.bar : 𝓞 E →+* 𝓞 E) = 𝔡 → (∀ P : Ideal (𝓞 E), P.IsPrime → 𝔡 ≤ P → P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P) → IsSquare (Ideal.absNorm 𝔡) := by sorry
