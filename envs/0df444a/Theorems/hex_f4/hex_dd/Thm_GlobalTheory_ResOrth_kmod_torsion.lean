-- Prove2me | Theorems.hex_f4.hex_dd.Thm_GlobalTheory_ResOrth_kmod_torsion
-- name    : GlobalTheory.ResOrth.kmod_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:52.232497+00:00
-- url     : https://prove2.me/theorems/f4dd49a3-1643-55a5-aac1-6719dd7a83dc
-- title:
--   Res Orth: kmod torsion
-- statement:
--   The Res Orth construction uses the kmod torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBlochKatoLatticeDualOrthogonal.lean#L118-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBlochKatoLatticeDualOrthogonal.lean#L118-L133

import Mathlib
import Definitions.hex_53.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLatticeStatement
import Definitions.hex_5b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CobOfGen
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_2b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResOrth
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ResOrth.kmod_torsion {l : ℕ} (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (b : KmodO O) :
    ∃ n : ℕ, l ^ n • b = 0 := by sorry
