-- Prove2me | Theorems.hex_e1.hex_73.Thm_ReciprocityTheory_PGsh_Up_sub_lin_mem_sq
-- name    : ReciprocityTheory.PGsh.Up.sub_lin_mem_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T17:17:06.740649+00:00
-- url     : https://prove2.me/theorems/e173b81b-440b-5136-8c60-e19673a71ad8
-- title:
--   Up: sub lin mem sq
-- statement:
--   The Up construction uses the sub lin mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasLenLeOfSurj.lean#L143-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasLenLeOfSurj.lean#L143-L212

import Definitions.hex_56.hex_7e.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatement
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_44.hex_2b.Def_ReciprocityTheory_DualLattices_IsLocalOfIntegers
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_c7.hex_43.Def_ReciprocityTheory_DualLattices_EigenLiftsFrobenius
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}

theorem ReciprocityTheory.PGsh.Up.sub_lin_mem_sq (hv : v.Integers R) (D : Lifts H U X) (hdet : (valM D).det ≠ 0)
    (hbasis : H.AA.carrier = Submodule.span R (Set.range fun (α : Nb p g) (y : Nb p g) =>
      ∏ j, (algebraMap R C (D.ε j) * D.u j y) ^ (α j).val))
    {f : Nb p g → C} (hf : f ∈ augIdeal H.AA.carrier) :
    ∃ c : Ix g → R, (∀ k, algebraMap R C (c k) = linX D f k) ∧
      f - ∑ k, c k • xL D k ∈ sqIdeal (augIdeal H.AA.carrier) := by sorry
