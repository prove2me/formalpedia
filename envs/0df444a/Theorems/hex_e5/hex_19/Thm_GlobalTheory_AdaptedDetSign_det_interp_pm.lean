-- Prove2me | Theorems.hex_e5.hex_19.Thm_GlobalTheory_AdaptedDetSign_det_interp_pm
-- name    : GlobalTheory.AdaptedDetSign.det_interp_pm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:46.656437+00:00
-- url     : https://prove2.me/theorems/e519455c-3b7a-5fd2-b633-3b385e6f00e2
-- title:
--   Adapted Det Sign: det interp pm
-- statement:
--   The Adapted Det Sign construction uses the det interp pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceW0PowFourEven.lean#L69-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceW0PowFourEven.lean#L69-L127

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmUnitPowFourIdempotentModEight
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicArithmetic_WeightCongruences_DvdNormSubOneOfIdempotentInterpolationRelNormOne
import Definitions.hex_a9.hex_f8.Def_Development_AutomorphicArithmetic_WeightCongruences_NormRootOfUnityQuadraticSubfield
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceW0PowFourEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AdaptedDet
open GlobalTheory GlobalTheory.AdaptedDetSign

theorem GlobalTheory.AdaptedDetSign.det_interp_pm {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    (D : Datum H) {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ D.La)
    (gam : D.La ≃ₗ[𝓞 E] D.La) (φ : D.La →ₗ[𝓞 E] (Fin r → E)) (A : Matrix (Fin r) (Fin r) E)
    (hinj : Function.Injective φ) (hspan : Submodule.span E (Set.range φ) = ⊤)
    (hA : ∀ x, φ (gam x) = A *ᵥ φ x)
    (hdet : A.det = 1 ∨ ((∃ m : ℕ, 0 < m ∧ A.det ^ m = 1) ∧ 4 ∣ Module.finrank ℚ E))
    (T : D.La →ₗ[ℤ] D.La) (hT : ∀ x, T x = H.w0 ^ 4 • gam x + (x - H.w0 ^ 4 • x)) :
    (4 : ℤ) ∣ (LinearMap.toMatrix b b T).det - 1 := by sorry
