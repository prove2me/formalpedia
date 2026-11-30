-- Prove2me | Theorems.hex_f5.hex_70.Thm_GlobalTheory_TwSys_ResidualCompare_good_rows_at_level_of_residual
-- name    : GlobalTheory.TwSys.ResidualCompare.good_rows_at_level_of_residual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:13:58.059552+00:00
-- url     : https://prove2.me/theorems/f570b85f-7c23-530c-aa87-319483a50f35
-- title:
--   Residual Compare: good rows at level of residual
-- statement:
--   The Residual Compare construction uses the good rows at level of residual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L154-L157

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)

theorem GlobalTheory.TwSys.ResidualCompare.good_rows_at_level_of_residual (h : ResidualBoundOddPrimes bkP) (i : X.Tw) (hl : nu X i = 0)
    (hg : ∀ s, goodS bkP i s → GalHyp bkP i s) :
    ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₂ bkP i {s | goodS bkP i s} R n M := by sorry
