-- Prove2me | Theorems.hex_e6.hex_d9.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_det_last
-- name    : PositivityTheory.SiegelWeilFormula.Ldexb.det_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:43.162291+00:00
-- url     : https://prove2.me/theorems/e6d96616-3d7e-5e63-b947-d5e4c1d95c82
-- title:
--   Ldexb: det last
-- statement:
--   The Ldexb construction uses the det last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/DetLast.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/DetLast.lean#L14-L28

import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
import Definitions.hex_2e.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_DetLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Ldexb.det_last {R : Type} [CommRing R] {N n : ℕ} (h : n + 1 = N) (M : Matrix (Fin N) (Fin N) R)
    (hr : ∀ c, M (Ald.i0 h) c = if c = Ald.i0 h then 1 else 0) :
    M.det = (M.submatrix (Ald.em0 h) (Ald.em0 h)).det := by sorry
