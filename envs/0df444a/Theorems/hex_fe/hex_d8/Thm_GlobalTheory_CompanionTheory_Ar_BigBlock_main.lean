-- Prove2me | Theorems.hex_fe.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_main
-- name    : GlobalTheory.CompanionTheory.Ar.BigBlock.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:07.195044+00:00
-- url     : https://prove2.me/theorems/fed82857-259b-5e45-86d7-b0d01cdc0d05
-- title:
--   Big Block: main
-- statement:
--   The Big Block construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentDataIntersectionSum.lean#L243-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentDataIntersectionSum.lean#L243-L342

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_57.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundleStatement
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_e2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueLatOfChartBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSum
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BigBlock
open GlobalTheory.CompanionTheory.Ar.ChartTie

theorem GlobalTheory.CompanionTheory.Ar.BigBlock.main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (S₀ : Finset ℕ) (𝔐 : HodgeCpt Y S₀ Dc.y) (bg sm : CMType H → CMType H ⊕ CMType H) (i : ∀ τ, W τ →ₗ[Ω] 𝔐.Li) (s : CMType H → Fin (Dc.N - Dc.j) → 𝔐.Li) (aMu : K → ℤ) (e₀ : Ω), (∀ τ, Function.Injective (i τ)) → (∀ τ, LinearMap.range (i τ) = 𝔐.Vgen (bg τ) ⊔ 𝔐.Vgen (sm τ)) → (∀ τ, bg τ ≠ sm τ) → (∀ τ, labelRk D (bg τ) = Dc.j) → (∀ τ, labelRk D (sm τ) = Dc.N - Dc.j) → (∀ τ, (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsVB Dc.N ⊤) → (∀ τ, (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsChartOf (segreCoord Dc.y) (Dc.W τ).lat) → (∀ τ, LinearIndependent Ω (s τ)) → (∀ τ, Submodule.span Ω (Set.range (s τ)) = 𝔐.Vgen (sm τ)) → (Lat.tens (fun τ => Cusp.detLat (𝔐.V (sm τ)) (s τ)) (fun _ => -1)).IsDegOn Set.univ Dc.y aMu e₀ → ∃ Hd : HodgeData Dc, ∀ τ, Hd.F τ = (𝔐.Vgen (bg τ)).comap (i τ) := by sorry
