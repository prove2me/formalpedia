-- Prove2me | Theorems.hex_ef.hex_c8.Thm_GlobalTheory_PeriodQuot_iter_natCast_mul
-- name    : GlobalTheory.PeriodQuot.iter_natCast_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:09.123671+00:00
-- url     : https://prove2.me/theorems/efc8e281-4372-562e-abf1-bf67939ab4ee
-- title:
--   Period Quot: iter nat Cast mul
-- statement:
--   The Period Quot construction uses the iter nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisPeriodRatioMemUnramified.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisPeriodRatioMemUnramified.lean#L25-L29

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_9d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFilStatement
import Definitions.hex_ba.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvMemDeRhamFilNegOfExactDegreeStatement
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisPeriodRatioMemUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
open GlobalTheory GlobalTheory.PeriodQuot

theorem GlobalTheory.PeriodQuot.iter_natCast_mul {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] (f : A →ₐ[R] A)
    (j m q : ℕ) (a : A) : f^[j] ((m : A) ^ q * a) = (m : A) ^ q * f^[j] a := by sorry
