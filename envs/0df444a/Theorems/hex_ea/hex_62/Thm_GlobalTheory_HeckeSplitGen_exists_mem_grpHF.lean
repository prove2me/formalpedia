-- Prove2me | Theorems.hex_ea.hex_62.Thm_GlobalTheory_HeckeSplitGen_exists_mem_grpHF
-- name    : GlobalTheory.HeckeSplitGen.exists_mem_grpHF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:37:26.576183+00:00
-- url     : https://prove2.me/theorems/ea625e36-b4bd-5ad8-b772-6312d1d40e6d
-- title:
--   Hecke Split Gen: exists mem grp HF
-- statement:
--   The Hecke Split Gen construction uses the exists mem grp HF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L191-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L191-L250

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeSplitGen.exists_mem_grpHF (σ : E →ₐ[F] E) (N : ℕ) (hN : N ≠ 0) (δ : 𝓞 E) (Δ : 𝓞 F)
    (hΔ : algebraMap F E Δ = δ * δ) (α β : F) (hn : α * α - Δ * (β * β) ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hg : ∀ v ∉ T, GoodAt N (Δ : F) α β v)
    (hT : ∀ v ∈ T, ∃ e, IsSplitIdemF σ e ∧ e + cAF σ e = algebraMap (AF F) (AEF F E) (epv v)) :
    ∃ g ∈ grpHF σ N,
      (g : AEF F E) = mkE (F := F) (δ : E) (AF F) (pairA F (algebraMap _ _ α) 1) (pairA F (algebraMap _ _ β) 0) ∧
      ((g⁻¹ : (AEF F E)ˣ) : AEF F E) =
        mkE (F := F) (δ : E) (AF F) (pairA F (algebraMap _ _ (α / (α * α - Δ * (β * β)))) 1)
          (pairA F (algebraMap _ _ (-β / (α * α - Δ * (β * β)))) 0) := by sorry
