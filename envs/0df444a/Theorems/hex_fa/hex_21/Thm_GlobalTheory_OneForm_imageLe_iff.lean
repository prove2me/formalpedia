-- Prove2me | Theorems.hex_fa.hex_21.Thm_GlobalTheory_OneForm_imageLe_iff
-- name    : GlobalTheory.OneForm.imageLe_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:29.574331+00:00
-- url     : https://prove2.me/theorems/fa210c39-97dc-5613-b499-80725bf9215a
-- title:
--   One Form: image Le iff
-- statement:
--   The One Form construction uses the image Le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L341-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L341-L349

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.OneForm.imageLe_iff (R : RealDat D A Ks) (F : Face D A) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) :
    ImageLe (R.toCx F) P ψ ↔
      ∀ t, ∀ y ∈ LinearMap.range ((A.fam.R t).toF (A.fam.lvl P ψ) (rowSub R t)),
        ∃ y₀ ∈ LinearMap.range ((A.fam.R A.μ0).toF (A.fam.lvl P ψ) (rowSub R A.μ0)),
          R.Th A.μ0 (R.jX A.μ0 y₀) = R.Th t (R.jX t y) := by sorry
