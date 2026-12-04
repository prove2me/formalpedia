-- Prove2me | Theorems.hex_e4.hex_b1.Thm_Formalism_IndefR_Eqv_KerDiag_spanP_of
-- name    : Formalism.IndefR.Eqv.KerDiag.spanP_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:47.738784+00:00
-- url     : https://prove2.me/theorems/e4b1f4a4-5b2d-5e48-a2a6-602a1413b38c
-- title:
--   Ker Diag: span P of
-- statement:
--   The Ker Diag construction uses the span P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/VanishTranslates.lean#L64-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/VanishTranslates.lean#L64-L97

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_d7.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IoUniq
import Definitions.hex_71.hex_ed.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VanishKfLow
import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open Classical

theorem Formalism.IndefR.Eqv.KerDiag.spanP_of (h : DensLow R) : Formalism.IndefR.Eqv.Act.SpanP R := by sorry
