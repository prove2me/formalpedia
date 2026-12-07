-- Prove2me | Theorems.hex_f0.hex_e4.Thm_GlobalTheory_MtChr_blkOf_eq_one_iff
-- name    : GlobalTheory.MtChr.blkOf_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:18.602402+00:00
-- url     : https://prove2.me/theorems/f0e4c89e-9258-592e-a9d3-c17608375a99
-- title:
--   Mt Chr: blk Of eq one iff
-- statement:
--   The Mt Chr construction uses the blk Of eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdFrameLevelCharacterAtTypePlaceEq.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdFrameLevelCharacterAtTypePlaceEq.lean#L35-L41

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_12.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelCharacterAtTypePlaceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.MtChr

theorem GlobalTheory.MtChr.blkOf_eq_one_iff {n r t : ℕ} (a : Fin n) (ha : a.val < r + t) : blkOf r t a = 1 ↔ r ≤ a.val := by sorry
