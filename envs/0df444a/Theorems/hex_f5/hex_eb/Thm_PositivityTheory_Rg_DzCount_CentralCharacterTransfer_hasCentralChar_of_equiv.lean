-- Prove2me | Theorems.hex_f5.hex_eb.Thm_PositivityTheory_Rg_DzCount_CentralCharacterTransfer_hasCentralChar_of_equiv
-- name    : PositivityTheory.Rg.DzCount.CentralCharacterTransfer.hasCentralChar_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:43.439134+00:00
-- url     : https://prove2.me/theorems/f5eb2f38-f379-5ed6-bec8-8e7d0ad4c9aa
-- title:
--   Central Character Transfer: has Central Char of equiv
-- statement:
--   The Central Character Transfer construction uses the has Central Char of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/HasCentralCharOfEquiv.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/HasCentralCharOfEquiv.lean#L46-L52

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_a6.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_HasCentralCharOfEquiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.CentralCharacterTransfer

theorem PositivityTheory.Rg.DzCount.CentralCharacterTransfer.hasCentralChar_of_equiv {k V W : Type} [Field k] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {π : Representation ℂ (GL (Fin n) k) V} {σ : Representation ℂ (GL (Fin n) k) W} (φ : π.Equiv σ)
    {ω : kˣ →* ℂˣ} (h : HasCentralChar π ω) : HasCentralChar σ ω := by sorry
