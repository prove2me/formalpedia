-- Prove2me | Theorems.hex_fd.hex_f1.Thm_GlobalTheory_CellPieri_herm_inv
-- name    : GlobalTheory.CellPieri.herm_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:03.736927+00:00
-- url     : https://prove2.me/theorems/fdf1db03-5b94-5bf4-afc1-d0e91c362cb7
-- title:
--   Cell Pieri: herm inv
-- statement:
--   The Cell Pieri construction uses the herm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockProjectionBessel.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockProjectionBessel.lean#L86-L100

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KfinCoefMulSplit
import Definitions.hex_45.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupportStatement
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_ce.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBessel
import Theorems.hex_9b.hex_ee.Thm_PI_StabSplit_UnipW_herm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellPieri
variable {k r : ℕ}

theorem GlobalTheory.CellPieri.herm_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → Matrix ι ι ℂ} {Γ : Matrix ι ι ℂ} {d : ℕ}
    (hρ : IsFRep ρ Γ d) {om : ι → ℂ} {a g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ GG k r) (hg : g ∈ GG k r) (hom : ρ a *ᵥ om = om) (x : ι → ℂ) :
    herm Γ (ρ (a⁻¹ * g) *ᵥ x) om = herm Γ (ρ g *ᵥ x) om := by sorry
