-- Prove2me | Theorems.hex_e4.hex_92.Thm_UpperTheory_Dv_Thin_firstMinimumSq_eq_of_rationalIsometry_lattice
-- name    : UpperTheory.Dv.Thin.firstMinimumSq_eq_of_rationalIsometry_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:39:20.632364+00:00
-- url     : https://prove2.me/theorems/e4929e2c-fdca-5804-aa81-2caf962040ee
-- title:
--   Thin: first Minimum Sq eq of rational Isometry lattice
-- statement:
--   The Thin construction uses the first Minimum Sq eq of rational Isometry lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCover.lean#L117-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCover.lean#L117-L140

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_af.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMulStatement
import Definitions.hex_93.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonLevelCoverPullbackProbability
import Definitions.hex_9c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCuspFormPullbackGoodCover
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverPullbackMemBoundedCuspidalHolomorphic
import Definitions.hex_89.hex_71.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ThinCover
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC GlobalTheory.LevModel GlobalTheory.CovTop
noncomputable section
open UpperTheory UpperTheory.Dv UpperTheory.Dv.Thin
open scoped Matrix

theorem UpperTheory.Dv.Thin.firstMinimumSq_eq_of_rationalIsometry_lattice {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X X₂ : Data E r)
    (hΨ : ∀ τ, τ ∈ X₂.Ψ ↔ τ ∈ X.Ψ) (γ : GL (Fin r) E)
    (hΛ : ∀ v, v ∈ X₂.Λ ↔ (γ : Matrix (Fin r) (Fin r) E) *ᵥ v ∈ X.Λ)
    (hγ : ∀ v w, herm X.Gm ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) ((γ : Matrix (Fin r) (Fin r) E) *ᵥ w) =
      herm X₂.Gm v w) (hp : X.p0 = X₂.p0) (t : ℝ) (hc : ∀ τ, X.c τ = t) (hc₂ : ∀ τ, X₂.c τ = t)
    (x : Frame X₂.Ψ r) (x' : Frame X.Ψ r) (hrel : Moved X₂ X γ x x') : X.firstMinimumSq x' = X₂.firstMinimumSq x := by sorry
