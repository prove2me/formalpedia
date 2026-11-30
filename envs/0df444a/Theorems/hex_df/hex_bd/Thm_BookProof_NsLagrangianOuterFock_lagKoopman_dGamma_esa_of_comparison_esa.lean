-- Prove2me | Theorems.hex_df.hex_bd.Thm_BookProof_NsLagrangianOuterFock_lagKoopman_dGamma_esa_of_comparison_esa
-- name    : BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T21:32:21.588444+00:00
-- url     : https://prove2.me/theorems/dfbdc149-93fd-450b-83c3-3e2338a7e68b
-- title:
--   `BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa` (hN : EssentiallySelfAdjointOn (polyGaussCore (d := lagDim K)) (lagComparison S)) : EssentiallySelfAdjoint
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsLagrangianOuterFockEsa`.
--
--   `BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa` (hN : EssentiallySelfAdjointOn (polyGaussCore (d := lagDim K)) (lagComparison S)) : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K)) (polyGaussCore (d := lagDim K)) n)) (dGammaCoreOp (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K)) (lagKoopmanOp S) (polyGaussCore (d := lagDim K)))
--
--   Formalization note: Lean 4 identifier `BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa`.

-- Generated from ChapterNsLagrangianOuterFockEsa.lean — theorem BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_7b.Def_ChapterYangMillsNonAbelianEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_ed.hex_0b.Def_ChapterNavierStokesLagrangianCanonical
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_9a.hex_87.Def_ChapterNsLagrangianOuterFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ed.hex_0b.Def_ChapterNavierStokesLagrangianCanonical
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_48.hex_f6.Def_ChapterNsLagrangianDetFarisLavine
open BookProof.YangMillsNonAbelianEsa
open BookProof.DirectSumEsa
open BookProof.HermiteProductCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.PermSector BookProof.ReducedEsa
open BookProof.DirectSumEsa BookProof.SecondQuantizationCore
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LagrangianCanonical
open BookProof.NavierStokesFlow.LagrangianKatoRellich
open BookProof.NavierStokesFlow.ThreeComponent BookProof.NavierStokesFlow.IkebeKato
open BookProof.NsLagrangianDetFL

noncomputable section

variable {K : Type*} [Fintype K] (S : LagNsData K)

theorem BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa
    (hN : EssentiallySelfAdjointOn (polyGaussCore (d := lagDim K)) (lagComparison S)) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ => fockSectorCore (L2dSpace (lagDim K))
        (polyGaussCore (d := lagDim K)) (polyGaussCore (d := lagDim K)) n))
      (dGammaCoreOp (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K))
        (lagKoopmanOp S) (polyGaussCore (d := lagDim K))) := by sorry
