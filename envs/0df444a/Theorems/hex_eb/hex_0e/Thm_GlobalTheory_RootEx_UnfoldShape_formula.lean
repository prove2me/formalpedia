-- Prove2me | Theorems.hex_eb.hex_0e.Thm_GlobalTheory_RootEx_UnfoldShape_formula
-- name    : GlobalTheory.RootEx.UnfoldShape.formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:25.651779+00:00
-- url     : https://prove2.me/theorems/eb0e89cd-9f79-50b3-bfbc-b82e7460ecb9
-- title:
--   Unfold Shape: formula
-- statement:
--   The Unfold Shape construction uses the formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulVecAuxiliaryBasisVectorSumFinApply.lean#L303-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulVecAuxiliaryBasisVectorSumFinApply.lean#L303-L384

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.RootEx.UnfoldShape.formula {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1)
    {ν : Measure k} (hν : IsUnitVol ν) {L' : Submodule 𝒪[k] (n' → k)}
    {L : Submodule 𝒪[k] (n → k)} (hL : Submodule.IsLattice k L) (hle : L ≤ stdLat k n)
    {Ψ : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ}
    (hS : SuppIn Ψ (chainLat ϖ (c + 1) L') (chainLat ϖ c L))
    (hP : PeriodicMod ϖ Ψ (chainLat ϖ (c + 1) L') (chainLat ϖ c L))
    (T : Fin c → Finset (n ⊕ Fin c → k))
    (hT : ∀ i, IsReps ϖ (chainLat ϖ c L ⊓ Yle k n c (i.val + 1)) (T i))
    (x₀ : Matrix n n' k) (hx : MapsInto x₀ L' L) :
    opE ψ ν 1 Ψ x₀ = (resCard k : ℂ) ^ expo c (Fintype.card n) /
        (L.toAddSubgroup.relIndex (stdLat k n).toAddSubgroup : ℂ) ^ c *
      ∑ w ∈ Fintype.piFinset T, term ϖ ψ Ψ x₀ w := by sorry
