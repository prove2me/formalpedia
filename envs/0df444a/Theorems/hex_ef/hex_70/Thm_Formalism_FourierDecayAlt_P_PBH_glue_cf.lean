-- Prove2me | Theorems.hex_ef.hex_70.Thm_Formalism_FourierDecayAlt_P_PBH_glue_cf
-- name    : Formalism.FourierDecayAlt.P.PBH.glue_cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:09:10.194194+00:00
-- url     : https://prove2.me/theorems/ef7053ce-2e93-519d-9f60-b41612677a5a
-- title:
--   PBH: glue cf
-- statement:
--   The PBH construction uses the glue cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockRelationTwistedHeight.lean#L175-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockRelationTwistedHeight.lean#L175-L195

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {z z' : Fin (2 * ρ + k + 1) → ℂ} {π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp)} {π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)}
  {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.PBH.glue_cf (c : Fin (1 + ρ) → ℂ) (c'' : P5.Cf ρ 0) :
    P5.glue 1 c (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (cfEquiv ρ) c'') =
      consC (c ⟨0, by omega⟩) (P5.glue 0 (0 : Fin ρ → ℂ) c'') := by sorry
