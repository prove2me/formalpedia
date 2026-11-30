-- Prove2me | Theorems.hex_e1.hex_a9.Thm_GlobalTheory_GenericIso_isPullback_over
-- name    : GlobalTheory.GenericIso.isPullback_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:04.413138+00:00
-- url     : https://prove2.me/theorems/e1a964e5-1bbe-42da-ab27-e616d499203d
-- title:
--   Generic Iso: is Pullback over
-- statement:
--   The Generic Iso construction uses the is Pullback over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoGenericOfDenseFibres.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoGenericOfDenseFibres.lean#L25-L33

import Mathlib
import Definitions.hex_fb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowSmulKerEqZeroOfDense
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericIso

theorem GlobalTheory.GenericIso.isPullback_over {S T : Scheme.{0}} (t : T ⟶ S) {X' X : Over S} (h : X' ⟶ X) :
    IsPullback (pullback.fst X'.hom t) ((Over.pullback t).map h).left h.left
      (pullback.fst X.hom t) := by sorry
