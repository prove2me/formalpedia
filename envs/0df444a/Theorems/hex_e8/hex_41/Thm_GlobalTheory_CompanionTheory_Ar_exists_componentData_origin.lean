-- Prove2me | Theorems.hex_e8.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_exists_componentData_origin
-- name    : GlobalTheory.CompanionTheory.Ar.exists_componentData_origin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:49.907578+00:00
-- url     : https://prove2.me/theorems/e841a7fb-e5ac-59f0-a441-78dd3ce603d1
-- title:
--   Ar: exists component Data origin
-- statement:
--   The Ar construction uses the exists component Data origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionGenericBound.lean#L29-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionGenericBound.lean#L29-L134

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_3e.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalSncChartSystemStatement
import Definitions.hex_16.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncChartsStatement
import Definitions.hex_eb.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsClosedStatement
import Definitions.hex_f2.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairLatticeSumComapStatement
import Definitions.hex_55.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairLatticeDegreeBoundStatement
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSumStatement
import Definitions.hex_e2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLineStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_97.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGenericFibreOfSncStatement
import Definitions.hex_c8.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalOfTranscendenceDegreeStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_3e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundleStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGenericBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GroundTheory.Heights₂.Heights.LowerBoundFree

theorem GlobalTheory.CompanionTheory.Ar.exists_componentData_origin : Top.Given → Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem), IsFullIntersectionSystem II → Top.IsGlobal Xo l c Y → 1 ≤ D.p → 1 ≤ D.q → ∀ (Ω₀ : Type) [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X), IsCptGen ξ₀ → ∀ (S₀ S₁ : Finset ℕ) (sw : Bool), (∀ p ∈ S₀, p.Prime) → (∀ p ∈ S₁, p.Prime) → Disjoint S₁ S₀ → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S₀) → ∃ (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k)) (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ Ω) (W : CMType H → Type) (_ : ∀ τ, AddCommGroup (W τ)) (_ : ∀ τ, Module Ω (W τ)) (Dc : GroundTheory.Heights₂.Heights.LowerBoundFree.ComponentData II (CMType H) K J Ω W) (Hd : GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeData Dc) (Or : CptOrigin Y S₀ Dc Hd), genPt Or.𝔐.ξ₀ = genPt ξ₀ ∧ Dc.S = S₁ ∧ Dc.j = (if sw then D.q else D.p) ∧ Or.bg = (if sw then Sum.inr else Sum.inl) ∧ Or.𝔐.OmVB ∧ ∀ p ∈ S₀ ∪ S₁, HT.HTFree Or.𝔐 p := by sorry
