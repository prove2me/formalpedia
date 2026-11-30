-- Prove2me | Theorems.hex_ff.hex_d0.Thm_GlobalTheory_Published_DiscreteSeriesHermitianUnique_exists_intertwiner
-- name    : GlobalTheory.Published.DiscreteSeriesHermitianUnique.exists_intertwiner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:49:18.193268+00:00
-- url     : https://prove2.me/theorems/ffd09791-5183-5655-b18e-06f11f8ec9ff
-- title:
--   Discrete Series Hermitian Unique: exists intertwiner
-- statement:
--   The Discrete Series Hermitian Unique construction uses the exists intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesHermitianUniqueOfClassification.lean#L103-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesHermitianUniqueOfClassification.lean#L103-L115

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_9f.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LowKAddStrictAnti
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.DiscreteSeriesHermitianUnique.exists_intertwiner (h : DiscreteSeriesHermitianUnique) {D : D7} {V : HSp D}
    {S : D.what₂.Tau → SPar} (M M' : DSModel V S) :
    ∃ U : ∀ τ, M'.H τ ≃ₗᵢ[ℂ] M.H τ,
      ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ w, U τ (M'.rep τ g w) = M.rep τ g (U τ w) := by sorry
