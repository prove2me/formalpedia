-- Prove2me | Theorems.hex_f0.hex_a4.Thm_GlobalTheory_Cut_ShaBound_chiRatO_apply
-- name    : GlobalTheory.Cut.ShaBound.chiRatO_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:11.794066+00:00
-- url     : https://prove2.me/theorems/f0a462b1-f2c5-53b6-b8c3-aa533746d6eb
-- title:
--   Sha Bound: chi Rat O apply
-- statement:
--   The Sha Bound construction uses the chi Rat O apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L360-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L360-L367

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound

theorem GlobalTheory.Cut.ShaBound.chiRatO_apply (D : D7) (i : D.nd.Loc) (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ D.R.t) (g : GE D.nd) :
    chiRatO D.nd i c g 0 0 = algebraMap ℤ_[D.nd.l i] (D.nd.O i)
      ((cycZ D.host.E D.nd.Om (D.nd.l i) g ^ (-((c - 1 : ℕ) : ℤ)) : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) := by sorry
