-- Prove2me | Theorems.hex_fe.hex_c9.Thm_GlobalTheory_HopfQuot_quotMap_trivial
-- name    : GlobalTheory.HopfQuot.quotMap_trivial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:33:43.185046+00:00
-- url     : https://prove2.me/theorems/fec966d9-32ee-5a64-9e4c-817c915e9a5e
-- title:
--   Hopf Quot: quot Map trivial
-- statement:
--   The Hopf Quot construction uses the quot Map trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L44-L50

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_af.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernelStatement
import Definitions.hex_b6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVersc
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientFiniteCommGroupSchemeClosedSubgrou
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
noncomputable section
open GlobalTheory GlobalTheory.HopfQuot
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [IsCocomm k A]
  [Module.Finite k A] {C : Type} [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C]
  (π : A →ₐc[k] C)

theorem GlobalTheory.HopfQuot.quotMap_trivial (y : CartierDual k (CartierDual k A ⧸ kerIdeal (CartierDual.map π))) :
    π (quotMap π y) = algebraMap k C (counit (R := k) y) := by sorry
