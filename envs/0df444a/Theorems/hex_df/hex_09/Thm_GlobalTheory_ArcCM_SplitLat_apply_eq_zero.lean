-- Prove2me | Theorems.hex_df.hex_09.Thm_GlobalTheory_ArcCM_SplitLat_apply_eq_zero
-- name    : GlobalTheory.ArcCM.SplitLat.apply_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:26:36.710739+00:00
-- url     : https://prove2.me/theorems/df09bb8d-1d47-57fe-a337-d0f942cee792
-- title:
--   Split Lat: apply eq zero
-- statement:
--   The Split Lat construction uses the apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L256-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L256-L298

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceMulConjIntIffMemOfMulDifferentEqOne
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPoint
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
omit [IsCMField E]

theorem GlobalTheory.ArcCM.SplitLat.apply_eq_zero {g g' : ℕ} {M : Type} (ty : Fin g → (E →+* ℂ)) (ty' : Fin g' → (E →+* ℂ))
    (π : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (P : M → Fin g → ℂ) (hP : Submodule.span ℝ (Set.range P) = ⊤)
    (hπ : ∀ (a : 𝓞 E) m i, π (fun j => ty j a * P m j) i = ty' i a * π (P m) i) (i : Fin g') (z t : Fin g → ℂ)
    (ht : π t i = 0) (c : ℂ) (hz : ∀ j, ty j = ty' i → z j = c * t j) : π z i = 0 := by sorry
