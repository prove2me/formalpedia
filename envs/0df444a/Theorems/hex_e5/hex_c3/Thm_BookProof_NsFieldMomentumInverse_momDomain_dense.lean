-- Prove2me | Theorems.hex_e5.hex_c3.Thm_BookProof_NsFieldMomentumInverse_momDomain_dense
-- name    : BookProof.NsFieldMomentumInverse.momDomain_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T07:53:55.524606+00:00
-- url     : https://prove2.me/theorems/e5c3bfba-f70b-4dad-b842-f93cab2f0ea3
-- title:
--   `BookProof.NsFieldMomentumInverse.momDomain_dense` {m : W} (hm : m ≠ 0) : Dense ((momDomain m : Set (Lp ℂ 2 (volume : Measure W))))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsFieldMomentumInverse`.
--
--   `BookProof.NsFieldMomentumInverse.momDomain_dense` {m : W} (hm : m ≠ 0) : Dense ((momDomain m : Set (Lp ℂ 2 (volume : Measure W))))
--
--   Formalization note: Lean 4 identifier `BookProof.NsFieldMomentumInverse.momDomain_dense`.

-- Generated from ChapterNsFieldMomentumInverse.lean — theorem BookProof.NsFieldMomentumInverse.momDomain_dense
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Mathlib
import Definitions.hex_30.hex_36.Def_ChapterNsFieldMomentumInverse
open BookProof.NsFieldMomentumInverse



open MeasureTheory SchwartzMap FourierTransform
open BookProof.NsSpatialMultiplier BookProof.FourierMultiplierEsa BookProof.StrichartzWave

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem BookProof.NsFieldMomentumInverse.momDomain_dense {m : W} (hm : m ≠ 0) :
    Dense ((momDomain m : Set (Lp ℂ 2 (volume : Measure W)))) := by sorry
