-- Prove2me | Theorems.hex_ee.hex_ea.Thm_BookProof_EsaPair_dGamma_essentiallySelfAdjoint_ofBounded
-- name    : BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:52:47.541914+00:00
-- url     : https://prove2.me/theorems/eeea1bbb-6f1d-4c1e-8e31-e334a2f0cfac
-- title:
--   `BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded` (Hs : IPSpace) (B : (⊤ : Submodule ℂ Hs.carrier) →ₗ[ℂ] Hs.carrier) (hB : SymmetricOn ⊤ B) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEsaPairDGamma`.
--
--   `BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded` (Hs : IPSpace) (B : (⊤ : Submodule ℂ Hs.carrier) →ₗ[ℂ] Hs.carrier) (hB : SymmetricOn ⊤ B) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ a : (⊤ : Submodule ℂ Hs.carrier), ‖B a‖ ≤ C * ‖(a : Hs.carrier)‖) (D : Submodule ℂ Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs ⊤ D n)) (dGammaCoreOp Hs ⊤ B D)
--
--   Formalization note: Lean 4 identifier `BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded`.

-- Generated from ChapterEsaPairDGamma.lean — theorem BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_ef.hex_b1.Def_ChapterEsaPairDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_b3.hex_e2.Def_ChapterSirkTrotterKatoGalerkin
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.DirectSumEsa
open BookProof.TensorCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.EsaPair
open BookProof.SecondQuantizationCore

noncomputable section

variable {Hs : IPSpace} (P : ESAPair Hs)

theorem BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded (Hs : IPSpace)
    (B : (⊤ : Submodule ℂ Hs.carrier) →ₗ[ℂ] Hs.carrier) (hB : SymmetricOn ⊤ B) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ a : (⊤ : Submodule ℂ Hs.carrier), ‖B a‖ ≤ C * ‖(a : Hs.carrier)‖)
    (D : Submodule ℂ Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) :
    EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs ⊤ D n))
      (dGammaCoreOp Hs ⊤ B D) := by sorry
