-- Prove2me | Theorems.hex_f1.hex_db.Thm_GlobalTheory_CompanionTheory_LeviChain_lF_eq
-- name    : GlobalTheory.CompanionTheory.LeviChain.lF_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:51.162241+00:00
-- url     : https://prove2.me/theorems/f1db2527-817a-511e-b4b6-0ef8c271a1b1
-- title:
--   Levi Chain: l F eq
-- statement:
--   The Levi Chain construction uses the l F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L239-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L239-L243

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}

theorem GlobalTheory.CompanionTheory.LeviChain.lF_eq (hm : Monotone lev) (E : Fin n → Fin n → Module.End ℂ V) {p q : Fin n} (hpq : lev p = lev q)
    (hx : x ∈ SU V lev) : lF E p q x = Th lev E p q x := by sorry
