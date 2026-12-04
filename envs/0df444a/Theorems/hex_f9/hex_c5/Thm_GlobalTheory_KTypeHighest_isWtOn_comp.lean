-- Prove2me | Theorems.hex_f9.hex_c5.Thm_GlobalTheory_KTypeHighest_isWtOn_comp
-- name    : GlobalTheory.KTypeHighest.isWtOn_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:04:56.225141+00:00
-- url     : https://prove2.me/theorems/f9c53ba4-6eee-52ee-8053-08dc9034e8ce
-- title:
--   KType Highest: is Wt On comp
-- statement:
--   The KType Highest construction uses the is Wt On comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MaxCompactIrreducibleHasHighestWeightAndIso.lean#L114-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MaxCompactIrreducibleHasHighestWeightAndIso.lean#L114-L140

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_53.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceHasWeightVectorStatement
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspaceStatement
import Definitions.hex_38.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactSpanHighestWeightLineStatement
import Definitions.hex_d8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKEquivariantGraphGoursatStatement
import Definitions.hex_3d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.KTypeHighest.isWtOn_comp {S S' : Submodule ℂ H} (hKS : Formalism.MainNotions.S.IsKStableOn ε ρ S)
    (hKS' : Formalism.MainNotions.S.IsKStableOn ε ρ S') (hbot : S ⊓ S' = ⊥) {μ : Fin n → ℝ} {s s' : H} (hs : s ∈ S)
    (hs' : s' ∈ S') (hw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ (s + s')) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ s ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ s' := by sorry
