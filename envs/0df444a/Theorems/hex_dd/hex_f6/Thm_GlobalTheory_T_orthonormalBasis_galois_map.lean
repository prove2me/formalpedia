-- Prove2me | Theorems.hex_dd.hex_f6.Thm_GlobalTheory_T_orthonormalBasis_galois_map
-- name    : GlobalTheory.T.orthonormalBasis_galois_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:45:33.683576+00:00
-- url     : https://prove2.me/theorems/ddf65a79-590f-5d33-92b8-54387b02ba53
-- title:
--   T: orthonormal Basis galois map
-- statement:
--   The T construction uses the orthonormal Basis galois map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthonormalBasisGaloisMapStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthonormalBasisGaloisMapStatement.lean#L9-L10

import Mathlib
import Definitions.hex_db.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMap
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_5e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orthonormalBasis_galois_map : ∀ (D : D7) (σ : D.host.E ≃ₐ[ℚ] D.host.E), (∀ a : D.host.K, σ (a : D.host.E) = (a : D.host.E)) → ∀ (N N' r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b → OnB D (fun j => (b j).map σ) := by sorry
