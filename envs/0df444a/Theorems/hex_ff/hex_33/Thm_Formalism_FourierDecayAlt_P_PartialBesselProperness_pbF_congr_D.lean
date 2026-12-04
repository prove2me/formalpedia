-- Prove2me | Theorems.hex_ff.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_pbF_congr_D
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.pbF_congr_D
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:41:23.292702+00:00
-- url     : https://prove2.me/theorems/ff33e4b5-6052-5a45-bb22-d4e734c49a3c
-- title:
--   Partial Bessel Properness: pb F congr D
-- statement:
--   The Partial Bessel Properness construction uses the pb F congr D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LettersPassPartialBessel.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LettersPassPartialBessel.lean#L20-L44

import Definitions.hex_bb.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
import Definitions.hex_58.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffExists
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
import Definitions.hex_ad.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.pbF_congr_D (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    (hzS : B0.z = D.castV e (liftVec k p ρ Bj.z)) (i : ℕ) (hi : i ≤ n) {c0 : ℂ} {r : ℝ}
    {H1 H2 : B.Mat k n → (Wq →L[ℂ] Wp)}
    (h : ∀ g ∈ B.GV k n, dist (Dmin k n B0.z B0.z' g ⟨i, by omega⟩) c0 < r → H1 g = H2 g)
    {y : B.Mat k n} (hy : y ∈ B.GV k n) (hyD : dist (Dmin k n B0.z B0.z' y ⟨i, by omega⟩) c0 < r) :
    PBQ.pbF Bj B0 e H1 y = PBQ.pbF Bj B0 e H2 y := by sorry
