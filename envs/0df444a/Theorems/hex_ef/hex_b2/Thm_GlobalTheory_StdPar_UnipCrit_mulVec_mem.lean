-- Prove2me | Theorems.hex_ef.hex_b2.Thm_GlobalTheory_StdPar_UnipCrit_mulVec_mem
-- name    : GlobalTheory.StdPar.UnipCrit.mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:56.54583+00:00
-- url     : https://prove2.me/theorems/efb2463b-9edc-5acf-b9e4-9870911eb225
-- title:
--   Unip Crit: mul Vec mem
-- statement:
--   The Unip Crit construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L30-L42

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipCrit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : ℕ}
omit [NumberField E]

theorem GlobalTheory.StdPar.UnipCrit.mulVec_mem (X : Matrix (Fin n) (Fin r) E) (M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) (i : Fin r)
    (hM : ∀ j : Fin r, M *ᵥ (adMat F X)ᵀ j - (adMat F X)ᵀ j ∈ GlobalTheory.StdPar.colSpan F X {l | l < j ∧ l ≤ i})
    (I : Set (Fin r)) (hI : ∀ l ∈ I, ∀ m < l, m ∈ I) :
    ∀ y ∈ GlobalTheory.StdPar.colSpan F X I, M *ᵥ y ∈ GlobalTheory.StdPar.colSpan F X I := by sorry
