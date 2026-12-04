-- Prove2me | Theorems.hex_e5.hex_c5.Thm_GlobalTheory_CompanionTheory_CMMirror_bdet_val
-- name    : GlobalTheory.CompanionTheory.CMMirror.bdet_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:46.641717+00:00
-- url     : https://prove2.me/theorems/e5c564f3-eeaf-5d68-b5c0-0634c3cfedfd
-- title:
--   CMMirror: bdet val
-- statement:
--   The CMMirror construction uses the bdet val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L89-L98

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CMMirror.bdet_val {t : Set ι} [Fintype t] {g : GL ι R} {x : R}
    (hx : ((g : Matrix ι ι R).submatrix (Subtype.val : t → ι) Subtype.val).det = x) (hu : IsUnit x) :
    ((bdet t g : Rˣ) : R) = x := by sorry
