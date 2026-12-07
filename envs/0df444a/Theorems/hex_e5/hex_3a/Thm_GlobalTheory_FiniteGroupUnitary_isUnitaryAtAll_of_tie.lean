-- Prove2me | Theorems.hex_e5.hex_3a.Thm_GlobalTheory_FiniteGroupUnitary_isUnitaryAtAll_of_tie
-- name    : GlobalTheory.FiniteGroupUnitary.isUnitaryAtAll_of_tie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:56.270118+00:00
-- url     : https://prove2.me/theorems/e53a3c7d-7358-522a-8f03-44c2a49f8863
-- title:
--   Finite Group Unitary: is Unitary At All of tie
-- statement:
--   The Finite Group Unitary construction uses the is Unitary At All of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L132-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L132-L177

import Mathlib
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitaryAtAllRows
import Definitions.hex_24.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGoodRowsFiniteGroupActionStatement
import Definitions.hex_35.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupActionStatement
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FiniteGroupUnitary
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K]
  [NumberField K] [StarRing K] {ι : Γ →* G} {S : CSD K} {σ₀ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W}

theorem GlobalTheory.FiniteGroupUnitary.isUnitaryAtAll_of_tie (l : LevDatG G) (P : ClassPres ι S σ₀ ρ l.J l.χ) {G₀ : Type} [Group G₀]
    (act : Representation K G₀ S.Forms) (T : ActTie ι P l.Q l.ch act)
    (hσ : ∀ a : K, σ₀ (star a) = starRingEnd ℂ (σ₀ a))
    (hρ : ∀ γ x x', inner ℂ (ρ γ x) (ρ γ x') = inner ℂ x x')
    (hn : ∀ q ∈ l.Q, ∀ k ∈ l.J, q⁻¹ * k * q ∈ l.J) (hch : ∀ q, ∃ n : ℕ, 0 < n ∧ l.ch q ^ n = 1)
    (hrat : ∀ γ j, ∃ c : S.ιV → K, (∀ i, c i ∈ cmMax K) ∧ ρ γ (P.coef (S.bV j)) = ∑ i, σ₀ (c i) • P.coef (S.bV i)) :
    IsUnitaryAtAll S act := by sorry
