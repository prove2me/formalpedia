-- Prove2me | Theorems.hex_dc.hex_e7.Thm_GlobalTheory_SphJet_PsEquivar_psFunEquiv
-- name    : GlobalTheory.SphJet.PsEquivar.psFunEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:42.997647+00:00
-- url     : https://prove2.me/theorems/dce76635-6178-54ed-82b1-50c88f9b366f
-- title:
--   Ps Equivar: ps Fun Equiv
-- statement:
--   The Ps Equivar construction uses the ps Fun Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFunctionEquivalence.lean#L216-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFunctionEquivalence.lean#L216-L232

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.PsEquivar
open GlobalTheory.Dec.Local
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
  {j : W →ₗᵢ[ℂ] V}

theorem GlobalTheory.SphJet.PsEquivar.psFunEquiv : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (W : Type) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (w : W), IsHCParam lam →
    IsTau ε (lowK ε lam) τ w → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (u : V) (j : W →ₗᵢ[ℂ] V), LowData ε E (lowK ε lam) u j →
    TauTie ε E j τ → FunEquiv ε E j (ps ε lam τ w) := by sorry
