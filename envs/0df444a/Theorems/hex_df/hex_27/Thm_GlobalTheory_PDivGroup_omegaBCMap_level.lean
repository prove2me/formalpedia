-- Prove2me | Theorems.hex_df.hex_27.Thm_GlobalTheory_PDivGroup_omegaBCMap_level
-- name    : GlobalTheory.PDivGroup.omegaBCMap_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:19.44445+00:00
-- url     : https://prove2.me/theorems/df274fe0-e8e7-5a82-a39d-01fdc6707263
-- title:
--   PDiv Group: omega BCMap level
-- statement:
--   The PDiv Group construction uses the omega BCMap level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBaseChangeFiniteProjectiveReflexive.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBaseChangeFiniteProjectiveReflexive.lean#L118-L130

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv Coalgebra Bialgebra
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (G : PDivGroup p R)
variable {M : Type} [AddCommGroup M] [Module R M] (c : M →ₗ[R] G.omega)

theorem GlobalTheory.PDivGroup.omegaBCMap_level (n : ℕ) (x : R' ⊗[R] M) :
    (G.omegaBCMap c x).1 n =
      (G.cotBase_isBaseChange n).equiv (((G.omegaLevel n).comp c).baseChange R' x) := by sorry
