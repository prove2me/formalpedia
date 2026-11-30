-- Prove2me | Theorems.hex_f7.hex_65.Thm_BookProof_YangMillsNonAbelianEsa_weylPoly_eq_hamCoreS
-- name    : BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T21:05:43.814596+00:00
-- url     : https://prove2.me/theorems/f765baeb-bbdd-400b-80d5-b2bb14315e8e
-- title:
--   `BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS` {idx : Fin k → Fin d} (hidx : Function.Injective idx) {Φ : Fin r → MvPolynomial (Fin d) ℂ} (hΦ : ∀ j, RealCoeff (Φ j)) : wey
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsNonAbelianEsa`.
--
--   `BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS` {idx : Fin k → Fin d} (hidx : Function.Injective idx) {Φ : Fin r → MvPolynomial (Fin d) ℂ} (hΦ : ∀ j, RealCoeff (Φ j)) : weylPoly idx Φ = (((1 / 2 : ℝ)) : ℂ) • hamCoreS (polyW (weylPotPoly Φ)) (continuous_polyW _) (expBounded_polyW _) (Finset.image idx Finset.univ) + (((-1 / 2 : ℝ)) : ℂ) • (polyGaussCore (d := d)).subtype
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS`.

-- Generated from ChapterYangMillsNonAbelianEsa.lean — theorem BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_21.hex_7e.Def_ChapterDegKatoEsa
import Definitions.hex_41.hex_a8.Def_ChapterHermiteGraphApprox
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Mathlib
import Definitions.hex_59.hex_7b.Def_ChapterYangMillsNonAbelianEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.ChapterF7
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.QgHermiteFriedrichs
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsHermite



open MeasureTheory MvPolynomial
open BookProof.FarisLavine BookProof.ScalaronEsa
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgOneParticleCc BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.DegSchrodinger BookProof.DegKatoEsa
open BookProof.TensorCore BookProof.DirectSumEsa BookProof.SecondQuantizationCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {D : Submodule ℂ F}
variable {d : ℕ}
variable {d k r : ℕ}

theorem BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS {idx : Fin k → Fin d} (hidx : Function.Injective idx)
    {Φ : Fin r → MvPolynomial (Fin d) ℂ} (hΦ : ∀ j, RealCoeff (Φ j)) :
    weylPoly idx Φ
      = (((1 / 2 : ℝ)) : ℂ) • hamCoreS (polyW (weylPotPoly Φ)) (continuous_polyW _)
          (expBounded_polyW _) (Finset.image idx Finset.univ)
        + (((-1 / 2 : ℝ)) : ℂ) • (polyGaussCore (d := d)).subtype := by sorry
