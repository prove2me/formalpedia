-- Prove2me | Theorems.hex_e8.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_int4
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.int4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:29.569203+00:00
-- url     : https://prove2.me/theorems/e88ba743-b5d0-51d2-90bf-b8cd6e912100
-- title:
--   One Letter Pf: int4
-- statement:
--   The One Letter Pf construction uses the int4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L410-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L410-L419

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.int4 {α : Type} [MeasurableSpace α] {ν : Measure α} (f1 f2 f3 f4 : α → ℂ) (c d : ℂ)
    (i1 : Integrable f1 ν) (i2 : Integrable f2 ν) (i3 : Integrable f3 ν) (i4 : Integrable f4 ν) :
    ∫ a, f1 a + c * f2 a + d * f3 a + d * f4 a ∂ν = ∫ a, f1 a ∂ν + c * ∫ a, f2 a ∂ν + d * ∫ a, f3 a ∂ν +
      d * ∫ a, f4 a ∂ν := by sorry
