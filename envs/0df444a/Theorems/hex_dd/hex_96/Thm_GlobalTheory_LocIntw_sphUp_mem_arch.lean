-- Prove2me | Theorems.hex_dd.hex_96.Thm_GlobalTheory_LocIntw_sphUp_mem_arch
-- name    : GlobalTheory.LocIntw.sphUp_mem_arch
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:41:05.842324+00:00
-- url     : https://prove2.me/theorems/dd9617d8-4471-513b-b0e6-629ff1e94c3d
-- title:
--   Loc Intw: sph Up mem arch
-- statement:
--   The Loc Intw construction uses the sph Up mem arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L724-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBlockMatrixTwoByTwoFinEq.lean#L724-L727

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
variable (D : D7) (n : ℕ)

theorem GlobalTheory.LocIntw.sphUp_mem_arch (w : InfinitePlace D.host.F) (s : ℂ) :
    sphUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEw D.host.F D.host.E w) (KUpArch _ _ w) s ∈
      psUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEw D.host.F D.host.E w) (KUpArch _ _ w) 1 s := by sorry
