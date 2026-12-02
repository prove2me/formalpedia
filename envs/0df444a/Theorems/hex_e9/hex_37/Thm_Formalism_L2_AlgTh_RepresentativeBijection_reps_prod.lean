-- Prove2me | Theorems.hex_e9.hex_37.Thm_Formalism_L2_AlgTh_RepresentativeBijection_reps_prod
-- name    : Formalism.L2.AlgTh.RepresentativeBijection.reps_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:01.572177+00:00
-- url     : https://prove2.me/theorems/e937a317-befd-555c-9925-c5186216de21
-- title:
--   Representative Bijection: reps prod
-- statement:
--   The Representative Bijection construction uses the reps prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L238-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L238-L272

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]

theorem Formalism.L2.AlgTh.RepresentativeBijection.reps_prod {A B : AddSubgroup (M → ℂ)} {S : Finset (M → ℂ)} (hS : IsReps A B S) :
    ∃ S' : Finset (M' → ℂ), IsReps (prodSub e A) (prodSub e B) S' ∧ S'.card = S.card ^ Fintype.card I ∧
      ∀ G : (M' → ℂ) → ℂ, ∑ x ∈ S', G x = ∑ f ∈ Fintype.piFinset (fun _ : I => S), G (asm e f) := by sorry
