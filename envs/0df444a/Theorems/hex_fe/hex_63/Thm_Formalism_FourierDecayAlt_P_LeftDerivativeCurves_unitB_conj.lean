-- Prove2me | Theorems.hex_fe.hex_63.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_unitB_conj
-- name    : Formalism.FourierDecayAlt.P.LeftDerivativeCurves.unitB_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:26:32.508178+00:00
-- url     : https://prove2.me/theorems/fe63d0f1-cc43-4ab2-ad05-1b1af36f6fa4
-- title:
--   Left Derivative Curves: unit B conj
-- statement:
--   The Left Derivative Curves construction uses the unit B conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftDerivativeCurves.lean#L488-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftDerivativeCurves.lean#L488-L505

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LeftDerivativeCurves
open Qx2 (Good)
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}

theorem Formalism.FourierDecayAlt.P.LeftDerivativeCurves.unitB_conj {m : ℕ} {g : Mx k r} (hg : g ∈ UH (Hpk k r)) (Bs : Fin m → Fin (2 * r + k + 1) → ℂ)
    (a b : Fin m) :
    unitB (Hpk k r) (fun a => g⁻¹ *ᵥ Bs a) a b = g⁻¹ * unitB (Hpk k r) Bs a b * g := by sorry
