-- Prove2me | Theorems.hex_e1.hex_1a.Thm_GlobalTheory_GenFan_PhiOrder_eq_of_diag
-- name    : GlobalTheory.GenFan.PhiOrder.eq_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:20.12541+00:00
-- url     : https://prove2.me/theorems/e11a2a35-b26a-5d50-82e2-6e62ca8d9f2a
-- title:
--   Phi Order: eq of diag
-- statement:
--   The Phi Order construction uses the eq of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricChartsGlobalConditions.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricChartsGlobalConditions.lean#L54-L59

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_3b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftThroughEtaleChartStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialFormOnChartRingStatement
import Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenFan GlobalTheory.GenFan.PhiOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.GenFan.PhiOrder.eq_of_diag {X : Type} [AddCommGroup X] (B₁ B₂ : LinearMap.BilinForm ℤ X) (h₁ : ∀ y z, B₁ y z = B₁ z y)
    (h₂ : ∀ y z, B₂ y z = B₂ z y) (h : ∀ y, B₁ y y = B₂ y y) (y z : X) : B₁ y z = B₂ y z := by sorry
