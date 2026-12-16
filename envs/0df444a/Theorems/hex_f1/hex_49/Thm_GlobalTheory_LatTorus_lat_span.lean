-- Prove2me | Theorems.hex_f1.hex_49.Thm_GlobalTheory_LatTorus_lat_span
-- name    : GlobalTheory.LatTorus.lat_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:20:34.57869+00:00
-- url     : https://prove2.me/theorems/f149d820-7be0-505c-90dc-363fbf4571f1
-- title:
--   Lat Torus: lat span
-- statement:
--   The Lat Torus construction uses the lat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianVarietyUniformizationExists.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAbelianVarietyUniformizationExists.lean#L41-L46

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMultiplicationStableStatement
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLatticeStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationModuleUnitDualStatement
import Definitions.hex_0e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeRealEmbeddingEquivStatement
import Definitions.hex_09.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscreteStatement
import Definitions.hex_61.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageSpansRealStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDualIntegralImageStatement
import Definitions.hex_7a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPartStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdealStatement
import Definitions.hex_f3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianVarietyUniformizationExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatTorus

theorem GlobalTheory.LatTorus.lat_span (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ)
    (hφ : IsCMType φ) (n : ℕ) (e : Fin n ≃ I) (L : Submodule (OF E) E)
    (hL : ∃ N : ℕ, 0 < N ∧ ∀ x : 𝓞 E, (N : E) * algebraMap (𝓞 E) E x ∈ L) (Λ : Submodule ℤ (Fin n → ℂ))
    (hΛ : ∀ w, w ∈ Λ ↔ ∃ x ∈ L, w = fun j ↦ φ (e j) x) :
    Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤ := by sorry
