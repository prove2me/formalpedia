-- Prove2me | Theorems.hex_ee.hex_55.Thm_GlobalTheory_T_minor_bounds_on_chart_open
-- name    : GlobalTheory.T.minor_bounds_on_chart_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:00:35.909722+00:00
-- url     : https://prove2.me/theorems/ee558445-7a9c-567a-b918-f73c5559e890
-- title:
--   T: minor bounds on chart open
-- statement:
--   The T construction uses the minor bounds on chart open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorBoundsOnChartOpenStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorBoundsOnChartOpenStatement.lean#L20-L21

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorBoundsOnChartOpen
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_09.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariantStatement
import Definitions.hex_ce.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegularStatement
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_8c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionRegularFunctionsGoodPrimesStatement
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorBoundsOnChartOpenStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minor_bounds_on_chart_open : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) (W : Y.X.Opens) (p : ℕ), p.Prime → genericPoint Y.X ∈ W → ∀ {g : ℕ}, 0 < g → ∀ (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn), (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) → ∀ (U₁ : V.X.Opens) (m : ℕ) (f : ∀ k : ℕ, (Fin k → Fin (g + g)) → V.X.functionField), 0 < m → (∀ (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)) (z : V.G), V.j z ∈ U₁ → RegAt (V.j z) (f k τ) ∧ (UnitAt (V.j z) (f k τ) ↔ UnitAt z (minorAt (H * ((T (V.π z)).map V.φ)⁻¹) k hk τ))) → (AtTest V W p fun _ e y z yt => ⊤ ≤ yt ⁻¹ᵁ U₁ → ∀ (k : ℕ) (hk : k ≤ g), 0 < colMinor e.w (valMat V H (T (below y.1)) z) (Finset.univ.filter fun l : Fin g => (l : ℕ) < k) ∧ ∀ τ : Fin k → Fin (g + g), e.w (valAt (z ≫ V.j) (f k τ)) = (e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ) / colMinor e.w (valMat V H (T (below y.1)) z) (Finset.univ.filter fun l : Fin g => (l : ℕ) < k)) ^ m) → ∀ x ∈ U₁, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ (U' : V.X.Opens) (σ : ∀ k : ℕ, Fin k → Fin (g + g)), U' ≤ U₁ ∧ x ∈ U' ∧ (∀ (k : ℕ) (hk : k ≤ g), minorAt H k hk (σ k) ≠ 0) ∧ (∀ z : V.G, V.j z ∈ U' → ∀ (k : ℕ) (hk : k ≤ g), UnitAt z (minorAt (H * ((T (V.π z)).map V.φ)⁻¹) k hk (σ k))) ∧ (AtTest V W p fun _ e y z yt => ⊤ ≤ yt ⁻¹ᵁ U' → ∀ (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)), e.w (minorAt (valMat V H (T (below y.1)) z) k hk τ) ≤ e.w (minorAt (valMat V H (T (below y.1)) z) k hk (σ k))) := by sorry
