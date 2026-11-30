-- Prove2me | Theorems.hex_e0.hex_e2.Thm_GlobalTheory_ArcCM_SplitLat_exists_cmLat
-- name    : GlobalTheory.ArcCM.SplitLat.exists_cmLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:39:01.321301+00:00
-- url     : https://prove2.me/theorems/e0e2908a-9e79-42b7-98dd-a51d9fccaccd
-- title:
--   Split Lat: exists cm Lat
-- statement:
--   The Split Lat construction uses the exists cm Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L300-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L300-L394

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceMulConjIntIffMemOfMulDifferentEqOne
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPoint
import Theorems.hex_d8.hex_66.Thm_GlobalTheory_CM_LatModel_exists_cmLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.SplitLat
open GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ArcCM.SplitLat.exists_cmLat (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) {p q : ℕ} (Y : Data E r) (x : Frame Y.Ψ r) (hx : x ∈ Y.dom)
    (X : DataX E r) (hX : X.toData = Y) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (h𝔄 : 𝔄 ≠ 0)
    (h0 : 0 < Y.p0) (hrk : r = p + q + 2) (hp0 : Y.p0 = q + 1) (hΨ : ∀ τ : E →+* ℂ, τ ∈ Y.Ψ ↔ τ (H.rt : E) = H.rt0)
    (hΛ : X.Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ 𝔄, ∃ u ∈ X.L', v = a • u})
    (D : Datum H) {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe)
    (L : Y.Λ →ₗ[𝓞 E] D.La) (ξ : Fin r → E) (hξ : Y.IsIso ξ) (hL : L ⟨ξ, hξ.1⟩ = 0)
    (isom : ∀ a b : Y.Λ, herm Y.Gm a ξ = 0 → herm Y.Gm b ξ = 0 →
      ((D.EF (L a) (L b) : ℤ) : ℚ) = Algebra.trace ℚ E (-Y.ξ0 * herm Y.Gm a b))
    (onto : ∀ z, ∃ a : Y.Λ, herm Y.Gm a ξ = 0 ∧ L a = z)
    (pm : ∀ a : Y.Λ, herm Y.Gm a ξ = 0 → ∀ i, (∃ c : ℂ, ∀ n, perFr Y x a (ty i) n = c * perFr Y x ξ (ty i) n) →
      Pe (L a) i = 0)
    (La : ℝ) (lam : Fin (r - 2) → Fin r → E) (hl : SplitData X ξ La (hX ▸ x) lam) :
    ∃ Z : CMLat hP p q, ∀ j (τ : E →+* ℂ), ‖τ (Z.hh j : E)‖ ≤ La ^ 2 := by sorry
