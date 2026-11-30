-- Prove2me | Theorems.hex_f9.hex_91.Thm_GlobalTheory_PsiShiftProof_ker_mem_iff
-- name    : GlobalTheory.PsiShiftProof.ker_mem_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:56:22.890863+00:00
-- url     : https://prove2.me/theorems/f9918ba2-a695-4e94-9072-b5b866a404a9
-- title:
--   Psi Shift Proof: ker mem iff
-- statement:
--   The Psi Shift Proof construction uses the ker mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L99-L105

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ

theorem GlobalTheory.PsiShiftProof.ker_mem_iff {a : ℤ} (h1 : 2 - (l : ℤ) ≤ a) (h2 : a ≤ 1) {x : k⸨X⸩} (hx : ψ x = 0) :
    x ∈ Dp k a ↔ ι x ∈ Dp k (l * a) := by sorry
