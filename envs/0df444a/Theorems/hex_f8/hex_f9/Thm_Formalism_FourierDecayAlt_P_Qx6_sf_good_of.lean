-- Prove2me | Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_of
-- name    : Formalism.FourierDecayAlt.P.Qx6.sf_good_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:38:04.385717+00:00
-- url     : https://prove2.me/theorems/f8f9a573-8e04-4184-8c83-e7dd58de30e7
-- title:
--   Qx6: sf good of
-- statement:
--   The Qx6 construction uses the sf good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L391-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L391-L404

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.sf_good_of (ho : IsOpen (UU Dc)) {T : Fn k r E → Fn k r E}
    (h1 : ∀ Φ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) (T Φ))
    (h2 : ∀ Φ Ψ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) Ψ →
      (∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → Φ c g = Ψ c g) →
      ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → T Φ c g = T Ψ c g)
    (h3 : ∀ Φ Ψ, SmoothFam k r L (UU Dc) Φ → SmoothFam k r L (UU Dc) Ψ → ∀ s : ℂ,
      ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → T (Φ + s • Ψ) c g = T Φ c g + s • T Ψ c g) :
    (sfData E L ho).Good T := by sorry
