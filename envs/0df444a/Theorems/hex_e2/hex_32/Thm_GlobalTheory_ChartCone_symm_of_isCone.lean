-- Prove2me | Theorems.hex_e2.hex_32.Thm_GlobalTheory_ChartCone_symm_of_isCone
-- name    : GlobalTheory.ChartCone.symm_of_isCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:59:37.12632+00:00
-- url     : https://prove2.me/theorems/e2325a0e-9b6d-5de5-bd8f-f82bfa6493af
-- title:
--   Chart Cone: symm of is Cone
-- statement:
--   The Chart Cone construction uses the symm of is Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtOfToricChart.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtOfToricChart.lean#L24-L28

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultipleStatement
import Definitions.hex_ea.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionCompIsoStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRingFormallyUnramifiedStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChart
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
open GlobalTheory GlobalTheory.ChartCone

theorem GlobalTheory.ChartCone.symm_of_isCone {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)) {X : Type}
    [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] {m : ℕ} {δ : Fin m → LinearMap.BilinForm ℤ X}
    (h : IsCone H.bar φ δ) : (∀ i y z, δ i y z = δ i z y) ∧ ∀ i, δ i ≠ 0 := by sorry
