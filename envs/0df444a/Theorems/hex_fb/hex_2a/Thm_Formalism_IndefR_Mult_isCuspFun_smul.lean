-- Prove2me | Theorems.hex_fb.hex_2a.Thm_Formalism_IndefR_Mult_isCuspFun_smul
-- name    : Formalism.IndefR.Mult.isCuspFun_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:57:49.268393+00:00
-- url     : https://prove2.me/theorems/fb2a6645-9058-4782-8eb3-ce4b298f5171
-- title:
--   Mult: is Cusp Fun smul
-- statement:
--   The Mult construction uses the is Cusp Fun smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultLemmas.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultLemmas.lean#L136-L139

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar}
variable (V)

theorem Formalism.IndefR.Mult.isCuspFun_smul {φ : GA D V → ℂ} (h : IsCuspFun V φ) (c : ℂ) : IsCuspFun V (c • φ) := by sorry
