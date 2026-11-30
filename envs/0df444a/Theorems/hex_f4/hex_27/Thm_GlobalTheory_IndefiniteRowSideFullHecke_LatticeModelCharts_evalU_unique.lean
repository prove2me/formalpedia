-- Prove2me | Theorems.hex_f4.hex_27.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_evalU_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.evalU_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:22.552878+00:00
-- url     : https://prove2.me/theorems/f427ea45-8ea1-5789-a4ff-32dba4d4a8f5
-- title:
--   Lattice Model Charts: eval U unique
-- statement:
--   The Lattice Model Charts construction uses the eval U unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L213-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LatticeModelCharts.lean#L213-L230

import Mathlib
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Cons NumberField
open scoped PowerSeries Cardinal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
attribute [instance] OLam.cr OLam.dom OLam.dvr OLam.alg OLam.fin
variable {p : ℕ} [Fact p.Prime]
attribute [instance] DVRing.cr DVRing.dom DVRing.dvr DVRing.cpl
open scoped PowerSeries.WithPiTopology

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.evalU_unique (V : Type) [CommRing V] [IsLocalRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (π : V) (hπ : π ∈ IsLocalRing.maximalIdeal V) (φ ψ : V⟦X⟧ →+* V)
    (hφ : ∀ a, φ (PowerSeries.C a) = a) (hφ' : φ PowerSeries.X = π)
    (hψ : ∀ a, ψ (PowerSeries.C a) = a) (hψ' : ψ PowerSeries.X = π) : φ = ψ := by sorry
