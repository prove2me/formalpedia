-- Prove2me | Theorems.hex_f8.hex_01.Thm_GlobalTheory_HolDict_BorelK_orth_of_not_cdom
-- name    : GlobalTheory.HolDict.BorelK.orth_of_not_cdom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:44:56.068433+00:00
-- url     : https://prove2.me/theorems/f8019499-008b-51e8-9435-9bc579f707c2
-- title:
--   Borel K: orth of not cdom
-- statement:
--   The Borel K construction uses the orth of not cdom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalLowestKtypeKilledByCompactRoots.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalLowestKtypeKilledByCompactRoots.lean#L77-L92

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}

theorem GlobalTheory.HolDict.BorelK.orth_of_not_cdom (hσ : IsURepOn (UJset ε) σ) {Λ μ : Fin n → ℝ} {w : H}
    (hw : IsWtOn (Formalism.REAL.Kset ε) σ μ w) (hμ : ¬ CDom ε μ Λ) :
    ∀ x ∈ sSup {S | IsKTypeOf ε σ Λ S}, ⟪w, x⟫_ℂ = 0 := by sorry
